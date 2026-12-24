#!/usr/bin/env python3
"""Serve only the packaged demo, using Python's standard library."""
import http.server,socket,ipaddress,webbrowser
from pathlib import Path
PORT=8765
HTML=Path(__file__).with_name('sectorlisp.html').read_bytes()
class Demo(http.server.BaseHTTPRequestHandler):
 def do_GET(self):
  if self.path.split('?',1)[0] not in ('/','/sectorlisp.html'):
   self.send_error(404);return
  self.send_response(200);self.send_header('Content-Type','text/html; charset=utf-8');self.send_header('Content-Length',str(len(HTML)));self.end_headers();self.wfile.write(HTML)
server=http.server.ThreadingHTTPServer(('0.0.0.0',PORT),Demo)
print('Sector Lisp demo server. Keep this window open; Ctrl-C stops it.')
print('This computer: http://localhost:%d/'%PORT)
addresses=set()
for item in socket.getaddrinfo(socket.gethostname(),None,socket.AF_INET):
 address=item[4][0]
 if not ipaddress.ip_address(address).is_loopback:addresses.add(address)
try:
 with socket.socket(socket.AF_INET,socket.SOCK_DGRAM) as route:
  route.connect(('192.0.2.1',9))  # Choose local route; no UDP payload is sent.
  addresses.add(route.getsockname()[0])
except OSError:pass
for address in sorted(addresses):print('Another computer on this LAN: http://%s:%d/'%(address,PORT))
if not addresses:print('Another computer: http://<this computer LAN IP>:%d/'%PORT)
webbrowser.open('http://localhost:%d/'%PORT)
try:server.serve_forever()
except KeyboardInterrupt:pass
finally:server.server_close()
