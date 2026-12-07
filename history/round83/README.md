# Round83 — convergent curve parametrizations and C12-free Theorem 1.1

The 29 added modules construct finite proper holomorphic disc presentations of
reduced analytic curves in nonsingular complex surfaces. The proof starts from
the previously proved Weierstrass preparation and local algebra, constructs a
punctured finite covering, lifts it to a logarithmic half-plane, proves a finite
deck period, and fills the center by the removable-singularity theorem.
Choosing the least period proves that each disc map is injective.

These constructions prove local path-connectedness and maximum-modulus rigidity
on the actual curve without C12. Consequently, the new **Theorem 1.1 needs only
A03 (Cartan B)** among the named standard inputs. Theorem 1.2 still needs
C12, A03, and A04. The metric consequences formerly called C13/C18 now use A04
alone. No new standard input or independent Ueda estimate was introduced.

**The global normalization theorem C12 is not proved here.** The finite local
disc family can repeat the same branch. Removing duplicate branches, relating
the separated fibers to prime curve stalks, and gluing a global Hausdorff
Riemann surface with a proper finite map remain to be done. A finite proper
local parametrization is not presented as the full C12 contract.

All Round82 Lean sources and sealed distributions are preserved. Read
NORMALIZATION_PROOF_JA.md, ASSUMPTIONS3_STANDARD_JA.md, MANUSCRIPT_MAPPING.md,
PUBLICATION_VERIFICATION_JA.md, and REVERIFY_JA.md. The four new endpoints are in
ManuscriptParametrizationFoundationsAssembly.lean. The ordinary Picard model,
prescribed conormal frames, arbitrary flat extension, and locally constant
U(1)-valued transition functions retain their previous meanings.

Allowed global logical axioms: propext, Classical.choice, Quot.sound. These are
distinct from the explicit named classical premises. GitHub/arXiv were not
modified by this round; existing publication decisions remain with the user.
