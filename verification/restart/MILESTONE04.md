# Rebuilt all-stalk rational-map extension adapter

For an integral original scheme X and a separated target Y locally of finite
type over S, actual compatible morphisms from EVERY original stalk extend
a supplied generic morphism eta to a global g:X→Y with the SAME generic
restriction. Arbitrary universe u is retained.

This is an intermediate adapter: it explicitly REQUIRES the all-stalk lifts
and their base/generic equations. It does not produce DVRs or valuative
lifts, does not construct a P1 coordinate, and does not assert finiteness.
No original-curve finite map has yet been reconstructed.

Proof uses pinned native RationalMap.ofFunctionField, actual stalk spreading,
maximal domain and toPartialMap. Final focused check exit0 in18.68s with
unchanged caps; exported endpoint uses only propext, Classical.choice,
Quot.sound. This source is newly rebuilt, not recovered from lost415.
