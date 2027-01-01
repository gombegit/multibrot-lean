/-  Actual middle and terminal PieceQc inputs, including the
literal based τ/σ lifts and physical normalization witnesses. -/
module
public import GeneralMultibrot.ActualB14SidePhysicalRoundAtlases
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex Bornology
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4200000
local notation "𝔻"=>ball (0:ℂ) 1
variable {d:ℕ}{hd:2≤d}{c:ℂ}{p:ℕ→ℕ}{l b:ℕ}{r Λ R C δ:ℝ}
    (Com:ActualSideCombinatorics p l b δ)(S:ActualSideMetrics hd c p l r Λ R C δ)

include Com in
theorem actual_side_middle_physical_packet (hr:1<r)(hΛ:1≤Λ)(hC:0≤C)(j i:ℕ)(hi:i<p (l*j)):
    ∃A:PhysicalPieceInput (SideMiddleIndex p l j i) r R C,
      A.atlas=actual_side_middle_round_atlas S hΛ j i hi∧A.data.u none=0∧
      ∀k,∃u:ℝ→ℂ,FullPath 𝔻 0 (A.data.u (some k)) u∧EqOn (A.data.p∘u) (S.τ j (sideMidIndexVal k)) (Icc 0 1):=by
  let P:=actual_side_middle_round_atlas S hΛ j i hi
  obtain ⟨x,s,hs,hSize,hBigA,hBigB,_⟩:=S.size j i hi
  have hO:=actual_side_middle_round_atlas_domain S hΛ j i hi
  have hBdd:ActualSideBdd (pieDomain P.A P.B r) (P.A.symm 1) C
      {k|k<p (l*(j+1)+1)∧k%p (l*j)=i} (S.τ j):=by
    rw[show pieDomain P.A P.B r=actualSideChartChildPiece p l S.χ r Λ j i from hO]
    rw[show P.A.symm 1=(S.χ j i).symm (1/(Λ:ℂ)) from sideScaleChart_symm_one _ (zero_lt_one.trans_le hΛ)]
    exact S.τ_bdd j i hi
  have hI(k:SideMiddleIndex p l j i):sideMidIndexVal k∈{k|k<p (l*(j+1)+1)∧k%p (l*j)=i}:=
    ⟨k.1.2.trans_le (Com.mono.monotone (Nat.le_succ _)),k.2⟩
  have hEnd(k:SideMiddleIndex p l j i):S.τ j (sideMidIndexVal k) 1=(P.B k).symm 1:=by
    have h:=(S.τ_pth j _ (hI k).1).2.2.2
    rw[Nat.mod_eq_of_lt (show sideMidIndexVal k < p (l*(j+1)) from k.1.2)] at h
    exact h
  have hSize':∀z,‖P.A z‖<r→‖z-x‖<R*s:=by
    intro z hz
    apply hSize z
    change ‖sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ) z‖<r at hz
    rwa[sideScaleChart_norm] at hz
  have hBigA':s/R≤diam {z:ℂ|‖P.A z‖=1}:=by
    have he:{z:ℂ|‖P.A z‖=1}={z:ℂ|Λ*‖S.χ j i z‖=1}:=by ext z;change ‖sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ) z‖=1↔Λ*‖S.χ j i z‖=1;rw[sideScaleChart_norm]
    rw[he];exact hBigA
  exact actual_side_based_piece_packet hr hC P _ sideMidIndexVal (S.τ j) hI hEnd hBdd x s hs hSize' hBigA'
    (fun k=>hBigB _ k.1.2 k.2)

lemma actual_round_mark_diam_lower (a:ℂ){ρ:ℝ}(hρ:0<ρ):
    ρ≤diam {z:ℂ|‖sideNormalizer a ρ hρ z‖=1}:=by
  let F:=sideNormalizer a ρ hρ
  let S:={z:ℂ|‖F z‖=1}
  have he:S=F.symm '' sphere (0:ℂ) 1:=by
    ext z;rw[←F.symm.preimage_symm];exact mem_sphere_zero_iff_norm.symm
  have hBound:IsBounded S:=by
    rw[he];exact ((isCompact_sphere _ _).image F.symm.continuous).isBounded
  have h1:F.symm 1∈S:=by change ‖F (F.symm 1)‖=1;simp
  have h2:F.symm (-1)∈S:=by change ‖F (F.symm (-1))‖=1;simp
  have h:=dist_le_diam_of_mem hBound h1 h2
  have he':dist (F.symm 1) (F.symm (-1))=2*ρ:=by
    rw[dist_eq_norm]
    change ‖(sideNormalizer a ρ hρ).symm 1-(sideNormalizer a ρ hρ).symm (-1)‖=2*ρ
    rw[side_normalizer_inverse,side_normalizer_inverse]
    rw[show (ρ:ℂ)*1+a-((ρ:ℂ)*(-1)+a)=(2:ℂ)*(ρ:ℂ) by ring,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_of_nonneg hρ.le]
  rw[he'] at h
  linarith

theorem actual_side_last_physical_packet (hr:1<r)(hΛ:1≤Λ)(hC:0≤C)(j i:ℕ)(hi:i<p (l*j)):
    ∃A:PhysicalPieceInput (SideLastIndex p l j i) r R C,
      A.atlas=actual_side_last_round_atlas S hΛ j i hi∧A.data.u none=0∧
      ∀k,∃u:ℝ→ℂ,FullPath 𝔻 0 (A.data.u (some k)) u∧EqOn (A.data.p∘u) (S.σ j (sideLastIndexVal k)) (Icc 0 1):=by
  let P:=actual_side_last_round_atlas S hΛ j i hi
  obtain ⟨x,s,hs,hSize,hBigA,_,hBig⟩:=S.size j i hi
  have hO:=actual_side_last_round_atlas_domain S hΛ j i hi
  have hBdd:ActualSideBdd (pieDomain P.A P.B r) (P.A.symm 1) C
      {k|k<p (l*j+1)∧k%p (l*j)=i} (S.σ j):=by
    rw[show pieDomain P.A P.B r=actualSideChartLastPiece d c p l S.χ S.ρ r Λ j i from hO]
    rw[show P.A.symm 1=(S.χ j i).symm (1/(Λ:ℂ)) from sideScaleChart_symm_one _ (zero_lt_one.trans_le hΛ)]
    exact S.σ_bdd j i hi
  have hI(k:SideLastIndex p l j i):sideLastIndexVal k∈{k|k<p (l*j+1)∧k%p (l*j)=i}:=⟨k.1.2,k.2⟩
  have hEnd(k:SideLastIndex p l j i):S.σ j (sideLastIndexVal k) 1=(P.B k).symm 1:=by
    rw[(S.σ_pth j _ (hI k).1).2.2.2]
    change _=(sideNormalizer _ _ (S.ρ_pos j (sideLastIndexVal k) k.1.2)).symm 1
    rw[side_normalizer_inverse,mul_one,add_comm]
  have hSize':∀z,‖P.A z‖<r→‖z-x‖<R*s:=by
    intro z hz
    apply hSize z
    change ‖sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ) z‖<r at hz
    rwa[sideScaleChart_norm] at hz
  have hBigA':s/R≤diam {z:ℂ|‖P.A z‖=1}:=by
    have he:{z:ℂ|‖P.A z‖=1}={z:ℂ|Λ*‖S.χ j i z‖=1}:=by ext z;change ‖sideScaleChart (S.χ j i) (zero_lt_one.trans_le hΛ) z‖=1↔Λ*‖S.χ j i z‖=1;rw[sideScaleChart_norm]
    rw[he];exact hBigA
  exact actual_side_based_piece_packet hr hC P _ sideLastIndexVal (S.σ j) hI hEnd hBdd x s hs hSize' hBigA'
    (fun k=>(hBig _ k.1.2 k.2).trans (actual_round_mark_diam_lower _ (S.ρ_pos j (sideLastIndexVal k) k.1.2)))

end GeneralMultibrot.ActualB14PieceQc
