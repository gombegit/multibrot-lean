/- True Green gap for a fixed unicritical reference polynomial's
first-exit coefficient. The actual support lies in the seed band
or below its first inverse height; this is smaller than the coarse
compact trap. Consequently the physical source contour and its
actual image are BOTH separated from the principal support while
the source remains inside the exact invariant-return domain.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePrincipalJointExterior
public import GeneralMultibrot.ExteriorCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualPrimitivePrincipalJointExterior
open GeneralMultibrot.ActualMRMTL2Operators
namespace GeneralMultibrot.ActualPrimitiveFixedReferenceGreenGaps
set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- Every nonzero first-exit coefficient comes from an actual
finite forward visit to a nonzero seed. -/
theorem actual_tower_nonzero_exit {Q:ℂ→ℂ}{A:Set ℂ}{α b μ:ℂ→ℂ}
    (hT:Tower Q A α b μ){z:ℂ}(hz:μ z≠0):
    ∃n:ℕ,Q^[n] z∉A∧b (Q^[n] z)≠0:=by
  by_cases hs:∀n,Q^[n] z∈A
  · exact (hz (hT.stay z hs)).elim
  · push_neg at hs
    obtain ⟨N,hN⟩:=hs
    have hw:∀N z,Q^[N] z∉A→μ z≠0→∃n:ℕ,Q^[n] z∉A∧b (Q^[n] z)≠0:=by
      intro N
      induction N with
      | zero=>
        intro w hW hw
        refine ⟨0,hW,?_⟩
        simpa[hT.out w hW] using hw
      | succ N ih=>
        intro w hW hw
        by_cases h:w∈A
        · have hNext:μ (Q w)≠0:=fun he=>hw (by rw[hT.inn w h,he,mul_zero])
          obtain ⟨n,hn,hb⟩:=ih (Q w) (by rwa[←iterate_succ_apply]) hNext
          exact ⟨n+1,by rwa[iterate_succ_apply],by rwa[iterate_succ_apply]⟩
        · exact ⟨0,h,by simpa[hT.out w h] using hw⟩
    exact hw N z hN hz

/-- Actual support from arbitrary continuous seed; the preceding
nonzero exit result handles all finite times simultaneously. -/
theorem actual_green_seed_support {d:ℕ}(hd:2≤d)(a:ℂ)
    {b c:ℝ}{A K:Set ℂ}{α β:ℂ→ℂ}(g:C(K,ℂ))
    (hK:K⊆{z:ℂ|greenPotential d a z∈Icc b c})
    (hβ:Tower (criticalIter d a) A α (seedExt g) β):
    ∀z,β z≠0→ greenPotential d a z∈Icc 0 (c/(d:ℝ))∪Icc b c:=by
  intro z hz
  obtain ⟨n,hn,hSeed⟩:=actual_tower_nonzero_exit hβ hz
  have hIn:(criticalIter d a)^[n] z∈K:=by
    by_contra hnot
    exact hSeed (seedExt_out g hnot)
  have hBand:=hK hIn
  have hdR:1≤(d:ℝ):=by exact_mod_cast (by omega:1≤d)
  rcases Nat.eq_zero_or_pos n with rfl|hpos
  · exact Or.inr (by simpa using hBand)
  · left;refine ⟨greenPotential_nonneg d hd a z,?_⟩
    have hpow:(d:ℝ)≤(d:ℝ)^n:=by
      simpa only[pow_one] using pow_le_pow_right₀ hdR (by omega:1≤n)
    have hle: (d:ℝ)^n*greenPotential d a z≤c:=by
      simpa only [greenPotential_iterate d hd] using hBand.2
    apply (le_div_iff₀ (by positivity:(0:ℝ)<d)).2
    rw[mul_comm]
    exact (mul_le_mul_of_nonneg_right hpow (greenPotential_nonneg d hd a z)).trans hle

/-- Actual compact support gap and both contour levels. -/
theorem actual_two_green_contour_gaps {d:ℕ}(hd:2≤d)(a:ℂ)
    {b c h:ℝ}(hb:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h):
    ∃e r:ℝ,c/(d:ℝ)<e∧e<h∧0<r∧
      IsCompact {z:ℂ|greenPotential d a z∈Icc 0 (c/(d:ℝ))∪Icc b c}∧
      IsCompact {z:ℂ|greenPotential d a z=e∨greenPotential d a z=(d:ℝ)*e}∧
      (∀z:ℂ,greenPotential d a z=e→ greenPotential d a z<h)∧
      ∀z:ℂ,greenPotential d a z=e∨greenPotential d a z=(d:ℝ)*e→
        ∀w:ℂ,greenPotential d a w∈Icc 0 (c/(d:ℝ))∪Icc b c → r≤‖w-z‖:=by
  have hdR:1<(d:ℝ):=by exact_mod_cast (by omega:1<d)
  have hd0:0<(d:ℝ):=zero_lt_one.trans hdR
  have hcH:c/(d:ℝ)<h:=(div_lt_iff₀ hd0).2 (by linarith)
  let e:ℝ:=(c/(d:ℝ)+h)/2
  have hce:c/(d:ℝ)<e:=by dsimp[e];linarith
  have heh:e<h:=by dsimp[e];linarith
  have hde:c<(d:ℝ)*e:=by
    have := (div_lt_iff₀ hd0).1 hce
    linarith
  have hc0:0<c:=hb.trans (hhb.trans_le hbc)
  have hdivC:c/(d:ℝ)≤c:=div_le_self hc0.le hdR.le
  let L:={z:ℂ|greenPotential d a z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  let C:={z:ℂ|greenPotential d a z=e∨greenPotential d a z=(d:ℝ)*e}
  have hL:IsCompact L:=isCompact_greenSet hd a (isCompact_Icc.union isCompact_Icc)
  have hC:IsCompact C:=by
    change IsCompact ({z:ℂ|greenPotential d a z=e}∪{z:ℂ|greenPotential d a z=(d:ℝ)*e})
    exact (isCompact_greenLevel hd a e).union (isCompact_greenLevel hd a ((d:ℝ)*e))
  have hDis:C⊆Lᶜ:=by
    intro z hz hLz
    rcases hz with he|he
    · rcases hLz with hl|hl
      · linarith[hl.2]
      · linarith[hl.1]
    · rcases hLz with hl|hl
      · linarith[hl.2]
      · linarith[hl.2]
  obtain ⟨r,hr,hR⟩:=hC.exists_cthickening_subset_open hL.isClosed.isOpen_compl hDis
  refine ⟨e,r,hce,heh,hr,hL,hC,fun z hz=>hz.symm ▸ heh,?_⟩
  intro z hz w hw
  by_contra hn
  have hD:w∈closedBall z r:=by
    rw[mem_closedBall,dist_eq_norm]
    exact (lt_of_not_ge hn).le
  exact (hR (closedBall_subset_cthickening hz r hD)) hw

end GeneralMultibrot.ActualPrimitiveFixedReferenceGreenGaps
