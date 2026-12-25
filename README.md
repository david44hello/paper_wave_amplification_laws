# Frequency-Averaged Wave Amplification Obeys Exact Resonance-Free Laws from Earthquakes to Tsunamis

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/SMTNR.QVMTK  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25628107  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25628106

## Abstract

Waves grow when they enter softer ground, shallower water, or narrower channels: earthquakes on sediments, tsunamis at a coast, sound in the ear, light at a surface. Internal reflections create sharp resonances that make amplification at any single frequency sensitive to every detail of the medium. We prove that its frequency average obeys universal, resonance-free laws across linear acoustic, elastic, shallow-water, and electromagnetic waves. For any lossless, uniformly positive, bounded-impedance one-dimensional layered or continuously varying medium overlying a uniform half-space and ending at a free surface, the Lorentzian-weighted mean of the squared surface-to-outcrop amplification at any bandwidth η > 0 equals exactly the incoming impedance divided by an effective surface impedance Z_eff(η) that contains no resonance and lies between (strictly for any non-uniform profile) the harmonic and arithmetic means of the impedance over travel time with explicit weight 2η e^(-2ητ). Matching the exponential mean depth τ̄ = (2η)⁻¹ to the quarter-wavelength cutoff depth (4f)⁻¹ (η = 2f), this replaces the empirical quarter-wavelength approximation of seismology with an exact finite-bandwidth identity and two-sided variational bounds, yields a sharp finite-band ceiling with constant π, and tightens the upper bound on Z_eff(η) to a geometric-mean bound whenever impedance is non-decreasing with depth. In the wide-band limit, an elementary Herglotz–Tauberian proof shows that only the two end impedances count for every uniformly positive, bounded profile admitting a surface Lebesgue limit, unconditionally completing the multi-layer conservation law for Normalized Energy Density at the surface, in every interior layer, and at every interface including the basement, and converting Green's 1838 shoaling rule for shallow-water waves into an exact averaged law for arbitrary uniformly positive, bounded non-WKB bathymetry and channel width admitting positive coastal limits at a reflecting wall. Passive causal viscoelasticity with positive relaxed modulus and uniformly bounded relaxation spectrum—or parallel velocity drag—can only lower the mean relative to the relaxed elastic baseline (and stays capped by the unrelaxed surface ratio in the wide-band limit when the Kelvin–Voigt viscosity vanishes, the density and unrelaxed modulus admit right surface Lebesgue limits, and the near-surface relaxation spectra are uniformly tight), while linear shallow-water bottom friction subtracts a nonnegative dissipation deficit below its lossy mobility and stays capped by Green's law in the wide-band limit. For coupled compressional and shear (P–SV) and three-dimensional anisotropic elastic strata at subcritical oblique incidence, where mode conversion breaks scalar invariants, we prove an exact matrix amplification law together with two-sided Cherkaev–Gibiansky Loewner bounds, and exhibit fast-layer counterexamples showing subcriticality in every layer is sharp. In two- and three-dimensional heterogeneous media and surface topography that are uniform outside a bounded region, the direction- and Gaussian-band-averaged squared scalar amplification is bounded above by (and equals whenever no trapped or guided modes intervene) the heat-kernel return probability ratio, yielding exact wide-band amplification factors at topographic ridges and corners. We test the theorems against direct time-domain wave simulations, analytical counterexamples, 945 measured shear-wave velocity profiles (invasive and non-invasive), and laboratory coastal bathymetry, and contrast the resulting 1D ceilings against empirical earthquake amplification across up to 1,723 Japanese strong-motion stations.

## Contents

- `paper/wave_amplification_laws_v1.pdf`: the paper (v1, 29 pages).
- `paper/wave_amplification_laws_v1.tex`: its LaTeX source.
- `paper/figures/fig1_piedmont_and_goto.pdf, paper/figures/fig2_openamp_and_tsunami.pdf, paper/figures/fig3_psv_and_topo_pde.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:55:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
