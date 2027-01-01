/- Actual finite side region, in already normalized plane coordinates.
The outer marked collar uses inversion; the inner collars are genuine
closed round-disk homeomorphisms. No comparison map is needed. -/
module
public import GeneralMultibrot.ActualDLSewnFineIslandFamily
public import GeneralMultibrot.ActualAKLSFiniteDiskExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDLSewnFineIslandFamily
namespace GeneralMultibrot.ActualNormalizedFilledEnd

def pieAnn (r:ℝ):Set ℂ:={w|1/r<‖w‖∧‖w‖<r}
def pieLow (r:ℝ):Set ℂ:={w|1/r<‖w‖∧‖w‖<1}
def pieDomain {ι:Type*}(A:ℂ≃ₜℂ)(B:ι→ℂ≃ₜℂ)(r:ℝ):Set ℂ:=
  {z|‖A z‖<r∧∀i:ι,1/r<‖B i z‖}
def pieCollar {ι:Type*}(A:ℂ≃ₜℂ)(B:ι→ℂ≃ₜℂ):Option ι→ℂ→ℂ
  | none => fun w => A.symm w⁻¹
  | some i => (B i).symm

private lemma inv_norm_ann {r:ℝ}(hr:1<r){w:ℂ}(hw:w∈pieAnn r):
    w⁻¹∈pieAnn r:=by
  have hp:0<r:=zero_lt_one.trans hr
  have hwpos:0<‖w‖:=(one_div_pos.2 hp).trans hw.1
  change 1/r<‖w⁻¹‖∧‖w⁻¹‖<r
  rw[norm_inv]
  constructor
  · simpa only[one_div] using (inv_lt_inv₀ hp hwpos).2 hw.2
  · have h:=(inv_lt_inv₀ hwpos (one_div_pos.2 hp)).2 hw.1
    simpa only[one_div,inv_inv] using h

theorem actual_literal_annular_pie {ι:Type*}[Fintype ι]
    (A:ℂ≃ₜℂ)(B:ι→ℂ≃ₜℂ){r R:ℝ}(hr:1<r)
    (hNest:∀i z,‖B i z‖<r→‖A z‖≤1/r)
    (hSib : ∀ i j, i ≠ j → ∀ z, ‖B i z‖ < r → r ≤ ‖B j z‖)
    (hHolA:DifferentiableOn ℂ A.symm (pieAnn r))
    (hHolB:∀i,DifferentiableOn ℂ (B i).symm (pieAnn r))
    (hSize:∀z,‖A z‖<r→‖z‖<R)
    (hBigA:1/R≤diam {z:ℂ|‖A z‖=1})
    (hBigB:∀i,1/R≤diam {z:ℂ|‖B i z‖=1}):
    let O:=pieDomain A B r
    let φ:=pieCollar A B
    (IsOpen O∧IsConnected O∧O⊆ball 0 R)∧
    (∀e,DifferentiableOn ℂ (φ e) (pieAnn r))∧
    (∀e,InjOn (φ e) (pieAnn r))∧
    (∀e,φ e '' pieAnn r⊆O)∧
    (∀e e',e≠e'→Disjoint (φ e '' pieAnn r) (φ e' '' pieAnn r))∧
    (∀e,1/R≤diam (φ e '' sphere 0 1))∧
    IsCompact (O\⋃e,φ e '' pieLow r)∧
    (∀C⊆O,IsCompact C→∃s>1/r,∀e w,1/r<‖w‖→‖w‖<s→φ e w∉C):=by
  classical
  intro O φ
  have hrp:0<r:=zero_lt_one.trans hr
  have hInv:0<1/r:=one_div_pos.2 hrp
  have hInv1:1/r<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hr
  have hInvR:1/r<r:=hInv1.trans hr
  let U:={z:ℂ|‖A z‖<r}
  let K:=fun i:ι=>{z:ℂ|‖B i z‖≤1/r}
  have hU:U=A.symm '' ball (0:ℂ) r:=by
    ext z;rw[←A.symm.preimage_symm];exact mem_ball_zero_iff.symm
  have hK(i:ι):K i=(B i).symm '' closedBall (0:ℂ) (1/r):=by
    ext z;rw[←(B i).symm.preimage_symm];exact mem_closedBall_zero_iff.symm
  have hEq:O=U\⋃i,K i:=by ext z;simp [O,pieDomain,U,K,not_le]
  have hUo:IsOpen U:=isOpen_lt A.continuous.norm continuous_const
  have hKup:∀i,IsCompact (K i):=by
    intro i;rw[hK];exact (isCompact_closedBall _ _).image (B i).symm.continuous
  have hKc:∀i,IsPreconnected (K i):=by
    intro i;rw[hK];exact isPreconnected_closedBall.image _ (B i).symm.continuous.continuousOn
  have hKf:∀i,IsPreconnected (K i)ᶜ:=by
    intro i;rw[hK,←(B i).symm.image_compl]
    exact (TauCeti.isPathConnected_compl_closedBall (by simp[Complex.rank_real_complex]) (0:ℂ) (1/r)).isConnected.isPreconnected.image _ (B i).symm.continuous.continuousOn
  have hKn:∀i,(K i).Nontrivial:=by
    intro i
    refine ⟨(B i).symm 0,?_,(B i).symm ((1/r:ℝ):ℂ),?_,?_⟩
    · change ‖B i ((B i).symm 0)‖≤1/r;simpa using hInv.le
    · change ‖B i ((B i).symm ((1/r:ℝ):ℂ))‖≤1/r
      rw [(B i).apply_symm_apply, Complex.norm_real, Real.norm_of_nonneg hInv.le]
    · intro h
      have he: (0:ℂ)=((1/r:ℝ):ℂ):=(B i).symm.injective h
      exact hInv.ne' (by exact_mod_cast he.symm)
  have hKU:∀i,K i⊆U:=fun i z hz=>(hNest i z (hz.trans_lt hInvR)).trans_lt hInvR
  have hDis:Pairwise (fun i j=>Disjoint (K i) (K j)):=by
    intro i j hij
    apply disjoint_left.2
    intro z hi hj
    exact not_le_of_gt hInvR ((hSib i j hij z (hi.trans_lt hInvR)).trans hj)
  have hOpre:IsPreconnected O:=by
    rw[hEq]
    have hp:IsPreconnected U:=by rw[hU];exact (convex_ball (0:ℂ) r).isPreconnected.image _ A.symm.continuous.continuousOn
    simpa using actual_disjoint_holes_exterior_preconnected hUo hp K hKup hKc hKf hKn hKU hDis Finset.univ
  have hOopen:IsOpen O:=by rw[hEq];exact hUo.sdiff (isCompact_iUnion hKup).isClosed
  have hOpoint:A.symm 1∈O:=by
    change ‖A (A.symm 1)‖<r∧_
    rw[A.apply_symm_apply,norm_one]
    refine ⟨hr,fun i=>lt_of_not_ge fun h=>?_⟩
    have H:=hNest i _ (h.trans_lt hInvR)
    rw[A.apply_symm_apply,norm_one] at H
    exact hInv1.not_ge H
  have hAnnOut:φ none '' pieAnn r={z:ℂ|1/r<‖A z‖∧‖A z‖<r}:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      change 1/r<‖A (A.symm w⁻¹)‖∧‖A (A.symm w⁻¹)‖<r
      rw [A.apply_symm_apply]
      exact inv_norm_ann hr hw
    · intro hz
      have hz':A z∈pieAnn r:=hz
      refine ⟨(A z)⁻¹,inv_norm_ann hr hz',?_⟩
      change A.symm ((A z)⁻¹)⁻¹=z
      simp
  have hAnnIn(i:ι):φ (some i) '' pieAnn r={z:ℂ|1/r<‖B i z‖∧‖B i z‖<r}:=by
    change (B i).symm '' pieAnn r=_
    rw[←(B i).symm.preimage_symm]
    rfl
  have hOutSub:φ none '' pieAnn r⊆O:=by
    rw[hAnnOut]
    intro z hz
    refine ⟨hz.2,fun i=>lt_of_not_ge fun h=>?_⟩
    exact hz.1.not_ge (hNest i z (h.trans_lt hInvR))
  have hInSub(i:ι):φ (some i) '' pieAnn r⊆O:=by
    rw[hAnnIn]
    intro z hz
    refine ⟨(hNest i z hz.2).trans_lt hInvR,fun j=>?_⟩
    by_cases he:j=i
    · simpa[he] using hz.1
    · exact hInvR.trans_le (hSib i j (fun h => he h.symm) z hz.2)
  have hOutLow:φ none '' pieLow r={z:ℂ|1<‖A z‖∧‖A z‖<r}:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      have hwpos:0<‖w‖:=hInv.trans hw.1
      change 1<‖A (A.symm w⁻¹)‖∧‖A (A.symm w⁻¹)‖<r
      rw[A.apply_symm_apply,norm_inv]
      constructor
      · simpa using (inv_lt_inv₀ zero_lt_one hwpos).2 hw.2
      · simpa [one_div] using (inv_lt_inv₀ hwpos hInv).2 hw.1
    · intro hz
      have hp:0<‖A z‖:=zero_lt_one.trans hz.1
      refine ⟨(A z)⁻¹,?_,?_⟩
      · change 1/r<‖(A z)⁻¹‖∧‖(A z)⁻¹‖<1
        rw[norm_inv]
        exact ⟨by simpa only[one_div] using (inv_lt_inv₀ hrp hp).2 hz.2,
          by simpa using (inv_lt_inv₀ hp zero_lt_one).2 hz.1⟩
      · change A.symm ((A z)⁻¹)⁻¹=z;simp
  have hInLow(i:ι):φ (some i) '' pieLow r={z:ℂ|1/r<‖B i z‖∧‖B i z‖<1}:=by
    change (B i).symm '' pieLow r=_
    rw[←(B i).symm.preimage_symm];rfl
  refine ⟨⟨hOopen,⟨⟨_,hOpoint⟩,hOpre⟩,fun z hz=>mem_ball_zero_iff.2 (hSize z hz.1)⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · exact hHolA.comp (differentiableOn_id.inv (fun w hw=>norm_pos_iff.1 (hInv.trans hw.1))) (fun w hw=>inv_norm_ann hr hw)
    · exact hHolB i
  · rintro (_|i)
    · intro x hx y hy he
      exact inv_injective (A.symm.injective he)
    · exact (B i).symm.injective.injOn
  · rintro (_|i)
    · exact hOutSub
    · exact hInSub i
  · rintro (_|i) (_|j) he
    · exact False.elim (he rfl)
    · rw[hAnnOut,hAnnIn]
      exact disjoint_left.2 (fun z hz hw=>hz.1.not_ge (hNest j z hw.2))
    · rw[hAnnIn,hAnnOut]
      exact disjoint_left.2 (fun z hz hw=>hw.1.not_ge (hNest i z hz.2))
    · rw[hAnnIn,hAnnIn]
      exact disjoint_left.2 (fun z hz hw=>hw.2.not_ge (hSib i j (fun h=>he (congrArg some h)) z hz.2))
  · rintro (_|i)
    · have h:φ none '' sphere (0:ℂ) 1={z|‖A z‖=1}:=by
        ext z;constructor
        · rintro ⟨w,hw,rfl⟩
          change ‖A (A.symm w⁻¹)‖=1
          simp[A.apply_symm_apply,norm_inv,mem_sphere_zero_iff_norm.1 hw]
        · intro hz
          change ‖A z‖ = 1 at hz
          refine ⟨(A z)⁻¹,mem_sphere_zero_iff_norm.2 (by simp[norm_inv,hz]),?_⟩
          change A.symm ((A z)⁻¹)⁻¹=z;simp
      rw[h];exact hBigA
    · change 1/R≤diam ((B i).symm '' sphere (0:ℂ) 1)
      have he:(B i).symm '' sphere (0:ℂ) 1={z:ℂ|‖B i z‖=1}:=by
        rw[←(B i).symm.preimage_symm];ext z;exact mem_sphere_zero_iff_norm
      rw[he];exact hBigB i
  · have he:O\⋃e,φ e '' pieLow r={z:ℂ|‖A z‖≤1∧∀i,1≤‖B i z‖}:=by
      ext z;constructor
      · intro hz
        refine ⟨le_of_not_gt (fun h=>hz.2 (mem_iUnion.2 ⟨none,hOutLow ▸ ⟨h,hz.1.1⟩⟩)),fun i=>?_⟩
        exact le_of_not_gt (fun h=>hz.2 (mem_iUnion.2 ⟨some i,hInLow i ▸ ⟨hz.1.2 i,h⟩⟩))
      · intro hz
        refine ⟨⟨hz.1.trans_lt hr,fun i=>hInv1.trans_le (hz.2 i)⟩,?_⟩
        intro h
        obtain ⟨e,he⟩:=mem_iUnion.1 h
        cases e with
        | none=>exact not_lt_of_ge hz.1 ((hOutLow ▸ he).1)
        | some i=>exact not_lt_of_ge (hz.2 i) ((hInLow i ▸ he).2)
    rw[he]
    have hc:IsCompact {z:ℂ|‖A z‖≤1}:=by
      have he':{z:ℂ|‖A z‖≤1}=A.symm '' closedBall (0:ℂ) 1:=by
        rw[←A.symm.preimage_symm];ext z;exact mem_closedBall_zero_iff.symm
      rw[he'];exact (isCompact_closedBall _ _).image A.symm.continuous
    have he':{z:ℂ|‖A z‖≤1∧∀i,1≤‖B i z‖}={z:ℂ|‖A z‖≤1}∩⋂i,{z:ℂ|1≤‖B i z‖}:=by ext z;simp
    rw[he']
    exact hc.inter_right (isClosed_iInter (fun i=>isClosed_le continuous_const (B i).continuous.norm))
  · intro C hC hCc
    by_cases hn:C.Nonempty
    · obtain ⟨a,ha,hamax⟩:=hCc.exists_isMaxOn hn A.continuous.norm.continuousOn
      choose b hb hbmin using fun i=>hCc.exists_isMinOn hn (B i).continuous.norm.continuousOn
      let t:ℝ:=max 1 ‖A a‖
      have ht:0<t:=zero_lt_one.trans_le (le_max_left _ _)
      have htR:t<r:=max_lt hr (hC ha).1
      have hInvt:1/r<1/t:=one_div_lt_one_div_of_lt ht htR
      have hMin:∀i,1/r<‖B i (b i)‖:=fun i=>(hC (hb i)).2 i
      let f:Option ι→ℝ:=fun e=>e.elim (1/t) (fun i=>‖B i (b i)‖)
      obtain ⟨e,_,he⟩:=Finset.exists_min_image (Finset.univ:Finset (Option ι)) f (by simp)
      refine ⟨f e,?_,?_⟩
      · cases e with
        | none=>exact hInvt
        | some i=>exact hMin i
      · intro e' w hw hw' hφ
        cases e' with
        | none=>
          have hwt:‖w‖<1/t:=hw'.trans_le (he none (by simp))
          have hNorm:‖A (φ none w)‖=‖w‖⁻¹:=by change ‖A (A.symm w⁻¹)‖=_;simp[norm_inv]
          have hBound:‖A (φ none w)‖≤t:=(hamax hφ).trans (le_max_right _ _)
          rw[hNorm] at hBound
          have hI:=(inv_lt_inv₀ (one_div_pos.2 ht) (hInv.trans hw)).2 hwt
          exact (not_lt_of_ge hBound) (by simpa [one_div] using hI)
        | some i=>
          have hwi:‖w‖<‖B i (b i)‖:=hw'.trans_le (he (some i) (by simp))
          have H:=hbmin i hφ
          change ‖B i (b i)‖≤‖B i ((B i).symm w)‖ at H
          rw[(B i).apply_symm_apply] at H
          exact hwi.not_ge H
    · refine ⟨1,hInv1,?_⟩
      intro e w h1 h2 h
      exact hn ⟨_,h⟩
end GeneralMultibrot.ActualNormalizedFilledEnd
