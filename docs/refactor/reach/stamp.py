#!/usr/bin/env python3
"""Prefix every stdin line with elapsed seconds since start (stdout, line-buffered)."""
import sys, time
t0 = time.time()
for line in sys.stdin.buffer:
    sys.stdout.buffer.write(b"%9.1f " % (time.time() - t0) + line)
    sys.stdout.buffer.flush()
