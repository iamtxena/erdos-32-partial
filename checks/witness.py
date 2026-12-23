#!/usr/bin/env python3
"""Standalone entry point for exact verification of Erdos Problem #32 witnesses and bounds."""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = os.path.normpath(os.path.join(HERE, '..', 'verify.py'))
sys.exit(subprocess.run([sys.executable, VERIFY, *sys.argv[1:]]).returncode)
