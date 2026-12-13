package main

import (
	"bufio"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"log"
	"net"
	"runtime/debug"
	"sync"
	"time"
)

func dns() {
	addrs, err := net.LookupHost("google.com")
	logErr(err)
	log.Println(addrs)

	names, err := net.LookupAddr(addrs[1])
	logErr(err)
	log.Println(names)
}

func cliServ() {
	ln, err := net.Listen("tcp", ":8080")
	logErr(err)
	log.Println("Server:", ln.Addr())
	defer ln.Close()

	cliConn, err := net.Dial("tcp", ":8080")
	logErr(err)
	defer cliConn.Close()
	log.Println("CliCli:", cliConn.LocalAddr())
	log.Println("CliServ:", cliConn.RemoteAddr())

	servConn, err := ln.Accept()
	logErr(err)
	defer servConn.Close()

	// conn is bi-directional byte stream.
	// directions do not interfere with each other.
	_, err = cliConn.Write([]byte("xxx\n"))
	logErr(err)
	log.Println("client written")

	servRead := bufio.NewReader(servConn)
	line, err := servRead.ReadString('\n')
	logErr(err)
	log.Printf("from client: %q", line)

	_, err = servConn.Write([]byte("yyy\n"))
	logErr(err)
	log.Println("server written")

	cliRead := bufio.NewReader(cliConn)
	line, err = cliRead.ReadString('\n')
	logErr(err)
	log.Printf("from server: %q", line)
}

type caKeys struct {
	cert *x509.Certificate
	priv ed25519.PrivateKey
}

func mkCAKeys() (caKeys, *x509.CertPool) {
	pub, priv, err := ed25519.GenerateKey(nil)
	logErr(err)
	tmpl := &x509.Certificate{
		NotAfter:              time.Now().Add(time.Hour),
		IsCA:                  true,
		BasicConstraintsValid: true,
	}
	// CA cert is root of trust. it's signed by itself.
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, pub, priv)
	logErr(err)
	cert, err := x509.ParseCertificate(der)
	logErr(err)

	// trust pool only has CA cert.
	pool := x509.NewCertPool()
	pool.AddCert(cert)
	return caKeys{cert, priv}, pool
}

func mkServerKeys(ca caKeys) tls.Certificate {
	pub, priv, err := ed25519.GenerateKey(nil)
	logErr(err)
	tmpl := &x509.Certificate{
		DNSNames: []string{"localhost"},
		NotAfter: time.Now().Add(time.Hour),
	}
	// CA signs server cert.
	der, err := x509.CreateCertificate(rand.Reader, tmpl, ca.cert, pub, ca.priv)
	logErr(err)
	leaf, err := x509.ParseCertificate(der)
	logErr(err)

	return tls.Certificate{Certificate: [][]byte{der}, PrivateKey: priv, Leaf: leaf}
}

func cliServTLS() {
	ca, pool := mkCAKeys()
	servCert := mkServerKeys(ca)

	ln, err := tls.Listen("tcp", ":8080", &tls.Config{
		Certificates: []tls.Certificate{servCert},
	})
	logErr(err)
	log.Println("Server:", ln.Addr())
	defer ln.Close()

	var servConn net.Conn
	var wg sync.WaitGroup
	wg.Go(func() {
		servConn0, err0 := ln.Accept()
		servConn = servConn0
		logErr(err0)

		// first Read/Write does handshake (establishes shared symmetric key).
		// server/client handshake need to be concurrent.
		servRead := bufio.NewReader(servConn)
		line, err := servRead.ReadString('\n')
		logErr(err)
		log.Printf("from client: %q", line)
	})

	cliConn, err := tls.Dial("tcp", ":8080", &tls.Config{
		RootCAs:    pool,
		ServerName: "localhost",
	})
	logErr(err)
	defer cliConn.Close()
	log.Println("CliCli:", cliConn.LocalAddr())
	log.Println("CliServ:", cliConn.RemoteAddr())

	_, err = cliConn.Write([]byte("xxx\n"))
	logErr(err)
	log.Println("client written")

	wg.Wait()
	defer servConn.Close()

	// after handshake, reads/writes are encrypted.
	// the kernel buffers them, so the rest of code can be sequential.
	_, err = servConn.Write([]byte("yyy\n"))
	logErr(err)
	log.Println("server written")

	cliRead := bufio.NewReader(cliConn)
	line, err := cliRead.ReadString('\n')
	logErr(err)
	log.Printf("from server: %q", line)
}

func main() {
	log.SetFlags(log.Lshortfile)
	log.Println("--- dns ---")
	dns()
	log.Println("--- cliServ ---")
	cliServ()
	log.Println("--- cliServTLS ---")
	cliServTLS()
}

func logErr(err error) {
	if err != nil {
		debug.PrintStack()
		log.Fatal(err)
	}
}
