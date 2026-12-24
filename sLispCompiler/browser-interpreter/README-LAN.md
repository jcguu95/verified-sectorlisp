# Play on your LAN

Extract all files into one folder on a computer connected to your LAN. With
Python 3 already installed, run:

```sh
python3 play-on-lan.py
```

On Windows, `py play-on-lan.py` is an alternative. The script opens the demo on
that computer and prints addresses for another computer on the same LAN. Keep
its terminal open; Ctrl-C stops the server. If prompted, permit incoming traffic
on the private network for port 8765.

You can also open `sectorlisp.html` directly, without a server. No browser
extension or Lean installation is needed.

The remote host preview URL is temporary and requires access to a private development network.
It is separate from this LAN server and from any future GitHub Pages deployment.
