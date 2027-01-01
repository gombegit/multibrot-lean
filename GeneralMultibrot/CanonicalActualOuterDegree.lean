/-
Private general-degree Multibrot. The actual normalized polynomial
outer-end degree is d, derived from genuine physical near-equipotential
fibers. No arbitrary covering multiplicity is assigned to the outer
end in the subsequent marked far-class square.
-/
module
public import GeneralMultibrot.CanonicalActualOuterGreenFilter
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.PolynomialCovering

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.PolynomialCovering
set_option maxHeartbeats 1800000

/-- Actual full outer collar over positive target Green height has
exact degree d, because all d genuine physical inverse points are
near the one outer frontier (rather than split among inner islands). -/
theorem actual_polynomial_outer_deck_degree {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H)
    {Y Y' : Set ℂ} {P Q T R : ℂ→ℂ} {h k : ℝ} {e : ℤ} (he : 0<e)
    (A : AF Y (𝓝ˢ (frontier {z:ℂ|greenPotential d c z<H/d})) P h)
    (Aonto : ∀ t>0,∃ O∈𝓝ˢ (frontier {z:ℂ|greenPotential d c z<H/d}),O∩Y⊆P '' S (min t h))
    (B : AF Y' (𝓝ˢ (frontier {z:ℂ|greenPotential d c z<H})) Q k)
    (hY : Y⊆{z:ℂ|greenPotential d c z<H/d})
    (hPre : ∀ z,criticalIter d c z∈Y'→z∈Y)
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Te : ∀ z∈S h,Q (T z)=criticalIter d c (P z))
    (Re : ∀ z∈S k,criticalIter d c (P (R z))=Q z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Tlow : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T z).im<ε)
    (Rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε) :
    e=(d:ℤ) := by
  obtain ⟨τ,hτ,hτh,_,δ,hδ,hCount⟩ :=
    actual_peripheral_deck_eq_physical_fiber he A B Tm Rm hRT hTR Te Re Tp Tlow Rlow 1 one_pos
  obtain ⟨O,hO,hOlow⟩ := Aonto τ hτ
  rw [min_eq_left hτh.le] at hOlow
  obtain ⟨O',hO',hFouter⟩ := actual_green_cover_outer_filter hd hc hH O hO
  let V := {z:ℂ|0<greenPotential d c z}
  have hV : IsOpen V := isOpen_lt continuous_const
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id))
  have hvFront : frontier {z:ℂ|greenPotential d c z<H}⊆V := by
    intro z hz
    rw [actual_green_frontier_level hd hc hH] at hz
    change 0<greenPotential d c z
    rw [show greenPotential d c z=H from hz]
    exact hH
  obtain ⟨δ',hδ',hLow⟩ := B.low (O'∩V) (inter_mem hO' (hV.mem_nhdsSet.mpr hvFront))
  let r := min δ (min δ' k)/2
  have hrmin : 0<min δ (min δ' k) := lt_min hδ (lt_min hδ' B.h_pos)
  have hr : 0<r := half_pos hrmin
  have hrδ : r<δ := (half_lt_self hrmin).trans_le (min_le_left _ _)
  have hrδ' : r<δ' := (half_lt_self hrmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrk : r<k := (half_lt_self hrmin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let w : ℂ := (r:ℂ)*I
  have hw : w∈S k := by simpa [w,S] using ⟨hr,hrk⟩
  have hLowW := hLow w hw (by simpa [w] using hrδ')
  have hQw : Q w∈Y' := B.maps hw
  have hcG : greenPotential d c c=0 := by
    have h := greenPotential_step d hd c 0
    rw [greenPotential_zero_of_mem hd hc,mul_zero] at h
    simpa [criticalIter,zero_pow (show d≠0 by omega)] using h
  have hne : Q w≠c := by
    intro heq
    have h := hLowW.2
    change 0<greenPotential d c (Q w) at h
    rw [heq,hcG] at h
    exact (lt_irrefl 0 h)
  have hEq : {v:ℂ|v∈P '' S τ∧criticalIter d c v=Q w}={v:ℂ|criticalIter d c v=Q w} := by
    ext v;constructor
    · exact And.right
    · intro hv
      change criticalIter d c v=Q w at hv
      have hvY : v∈Y := hPre v (hv.symm ▸ hQw)
      have hvO := hFouter v (hY hvY) (hv.symm ▸ hLowW.1)
      exact ⟨hOlow ⟨hvO,hvY⟩,hv⟩
  have hCard := hCount w hw (by simpa [w] using hrδ)
  rw [hEq,←Nat.card_coe_set_eq] at hCard
  change Nat.card {v:ℂ // criticalIter d c v=Q w}=e.toNat at hCard
  rw [criticalIter_fiber_natCard d (by omega) c (Q w) hne] at hCard
  omega

end GeneralMultibrot.CanonicalFullContinuum
