#!/usr/bin/env python3
"""Replaced on 2026-11-25 by cover/MF6/bin/mf_gen.py (MF6): one generator for every MF layer. It reads the country's
config from cover/MF3, MF2 or MF work/cfg (the latest copy), keeps MF4's record rules ("records", "foldRecords") and the
layouts of earlier generator versions ("_legacy"), so a regeneration reproduces the live MF.lean byte for byte
(cover/MF6/work/regen.txt). This file only forwards to it; the previous text is mf_gen.py.preMF6."""
import os, runpy, sys
sys.argv[0] = os.path.expanduser("global/loopholes/cover/MF6/bin/mf_gen.py")
runpy.run_path(sys.argv[0], run_name="__main__")
