/-
In every unicritical degree, no two distinct fixed-angle external rays
can land together at a nonzero point. This is the actual unlinking of
the ray pair and its genuine rotated copy, not the quadratic-only
observation that angle zero is the only fixed angle.
-/
module
public import GeneralMultibrot.ActualShortestPortraitSector
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualFiniteLandingPortrait
namespace GeneralMultibrot.ActualFixedRayUniqueness
set_option maxHeartbeats 1000000

/-- Actual fixed-angle rays at the same nonzero point have equal phase. -/
theorem one_fixed_landing_phase {d : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) (hx : x≠0) {A C : ℝ}
    (hA : A∈landingAngles d hd c x) (hC : C∈landingAngles d hd c x)
    (hAP : (phaseAngle A)^d=phaseAngle A) (hCP : (phaseAngle C)^d=phaseAngle C) :
    phaseAngle A=phaseAngle C := by
  by_contra hne
  obtain ⟨l,hlA,hlA1⟩ := normalize_angle_interval A C
  let B := C+l
  have hB : B∈landingAngles d hd c x := landingAngles_add_int hC l
  have hBph : phaseAngle B=phaseAngle C := phaseAngle_add_int C l
  have hAB : A<B := lt_of_le_of_ne hlA (fun he=>hne (by rw [he]; exact hBph))
  have hB1 : B<A+1 := hlA1
  have hBP : (phaseAngle B)^d=phaseAngle B := by rwa [hBph]
  have hAph : phaseAngle ((d:ℝ)*A)=phaseAngle A := by rw [phaseAngle_pow,hAP]
  have hBph' : phaseAngle ((d:ℝ)*B)=phaseAngle B := by rw [phaseAngle_pow,hBP]
  obtain ⟨kA,hkA⟩ := phaseAngle_eq_iff.mp hAph
  obtain ⟨kB,hkB⟩ := phaseAngle_eq_iff.mp hBph'
  let D : ℝ := d
  let Δ := B-A
  let k : ℤ := kB-kA
  have hD1 : 1<D := by dsimp [D]; exact_mod_cast (show 1<d by omega)
  have hD : 0<D := zero_lt_one.trans hD1
  have hΔ : 0<Δ := sub_pos.mpr hAB
  have hΔ1 : Δ<1 := by dsimp [Δ]; linarith
  have he : (D-1)*Δ=(k:ℝ) := by
    dsimp [D,Δ,k];push_cast;nlinarith
  have hk0R : 0<(k:ℝ) := he ▸ mul_pos (sub_pos.mpr hD1) hΔ
  have hk0 : 0<k := by exact_mod_cast hk0R
  have hk1R : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hkD : (k:ℝ)<D-1 := by rw [← he]; nlinarith [mul_pos (sub_pos.mpr hD1) (sub_pos.mpr hΔ1)]
  have hkD' : k<(d:ℤ)-1 := by
    exact_mod_cast (show (k:ℝ)<(d:ℝ)-1 from hkD)
  have hkD2 : (k:ℝ)≤D-2 := by
    have hkI : k≤(d:ℤ)-2 := by omega
    have hh : (k:ℝ)≤(((d:ℤ)-2:ℤ):ℝ) := Int.cast_le.mpr hkI
    push_cast at hh
    exact hh
  have hLower : 1/D<Δ := by
    apply (div_lt_iff₀ hD).mpr
    nlinarith
  have hUpper : Δ+1/D<1 := by
    have h : 1/D<1-Δ := by
      apply (div_lt_iff₀ hD).mpr
      nlinarith
    linarith
  have hη : 0<1/D := one_div_pos.mpr hD
  have hη1 : 1/D<1 := (div_lt_iff₀ hD).mpr (by linarith)
  let ω := phaseAngle (1/D)
  have hω : ω≠1 := by
    intro heω
    have hφ : phaseAngle (1/D)=phaseAngle 0 := by simpa [ω,phaseAngle] using heω
    obtain ⟨j,hj⟩ := phaseAngle_eq_iff.mp hφ
    have hj0 : 0<j := by
      have h : 0<(j:ℝ) := by linarith
      exact_mod_cast h
    have hj1 : j<1 := by
      have h : (j:ℝ)<1 := by linarith
      exact_mod_cast h
    omega
  have hxy : x≠ω*x := by
    intro he'
    apply hω
    have h1 : 1*x=ω*x := by simpa using he'
    exact (mul_right_cancel₀ hx h1).symm
  have hrotA : A+1/D∈landingAngles d hd c (ω*x) := by
    simpa [D,ω] using landingAngles_rotate hd hc hA 1
  have hrotB : B+1/D∈landingAngles d hd c (ω*x) := by
    simpa [D,ω] using landingAngles_rotate hd hc hB 1
  exact actual_unlink_real hd hc hxy hAB hB1 hA hB hrotA hrotB
    ⟨by linarith,by dsimp [Δ] at hLower; linarith⟩
    ⟨by linarith,by dsimp [Δ] at hUpper; linarith⟩

/-- A genuine fixed-angle ray at any noncritical periodic landing
anchor is its only incident phase. Actual period transfer first forces
every other incident ray to have period one, then the rotated-pair
argument applies in every degree. -/
theorem only_landing_phase_of_fixed_anchor {d p : ℕ} (hd : 2≤d)
    {c x : ℂ} (hc : c∈multibrotSet d) (hx : x≠0)
    (hp : ExactPeriodicPoint d c x p) (hμ : cycleMultiplier d c x p≠0)
    {A : ℝ} (hA : A∈landingAngles d hd c x)
    (hAP : (phaseAngle A)^d=phaseAngle A) :
    ∀ C∈landingAngles d hd c x,phaseAngle C=phaseAngle A := by
  intro C hC
  have hCP : (phaseAngle C)^d=phaseAngle C := by
    have h := periodic_anchor_forces_every_landing_phase hd hc hp hμ (n:=1) one_pos
      (norm_phaseAngle A) (norm_phaseAngle C) hA hC (by simpa using hAP)
    simpa using h
  exact (one_fixed_landing_phase hd hc hx hA hC hAP hCP).symm

end GeneralMultibrot.ActualFixedRayUniqueness
