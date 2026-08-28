# Audit of the horizontal fraction-field map

The existing `rawFracLocalMap p P` is the conjugated map

```lean
(fracBEquivFracE P).symm.toRingHom.comp
  ((algebraMap (FractionRing R) (FractionRing E)).comp
    (fracAEquivFracR p).toRingHom)
```

It is therefore defined from the original generic map through the two canonical
fraction-field equivalences.  The existing conjugated fraction-field square is
true by construction.  Before this round, the development did **not** prove the
compatibility

```lean
rawFracLocalMap p P
  (algebraMap (Localization.AtPrime p)
    (FractionRing (Localization.AtPrime p)) a)
=
algebraMap (Localization.AtPrime P)
  (FractionRing (Localization.AtPrime P))
  (algebraMap (Localization.AtPrime p)
    (Localization.AtPrime P) a).
```

Accordingly, the old map should be called the conjugated map, not the actual
fraction-field extension, until its equality with `actualFracLocalMap` has been
proved.  The latter is constructed by `IsFractionRing.lift` from the injective
actual map of prime localizations.
