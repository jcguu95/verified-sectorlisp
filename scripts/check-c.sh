#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p build
cc -std=gnu89 -Wno-implicit-int -Wno-implicit-function-declaration \
  -Wno-return-type tests/gc_probe.c upstream/bestline.c -o build/gc_probe
build/gc_probe
