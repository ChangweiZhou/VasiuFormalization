# Rebuilt Vasiu milestone 30 — actual Spec pushforward counit

Parent remote milestone: cfc30dd5802410052b5c2c321eadd0ad68dcbe9f.

For an actual affine g:X→Spec R and original structural map sX:X→Spec K, the canonical tilde counit of the ORIGINAL pushforward differential sheaf is now proved to be an isomorphism. The localization inputs are produced from the checked original differential restrictions and actual pushforward; the Γ(Spec R,top)-to-R scalar and basic-open normalization is explicit. No quasi-coherence, localization or counit hypothesis remains in this actual Spec theorem.

A small generic faithfulness receiver proves that equality on actual global section maps determines a module-sheaf morphism when its SOURCE counit is an isomorphism, and reconstructing a morphism from its global map returns the same morphism. It assumes no target quasi-coherence.

Both named final checks exited zero (12.34s and 5.76s), under unchanged Lean 4.28 fixed limits. Printed axioms are only propext, Classical.choice, Quot.sound. No aggregate/CI pass is claimed.

The actual P1-chart restriction transport is still a separate pending attachment: this milestone does not silently identify restricted original Ω with Ω for a newly chosen structure map. Global trace gluing and numerical residue/Mittag–Leffler conclusions remain open.
