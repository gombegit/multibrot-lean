/-
Extract the actual entire family of deleted sectors from selected
strip pruning, retaining true angular width at each pullback.
This discharges the finite-above-threshold maximality premise; all
integer shifts and all d excluded sectors are included.
-/
module
public import GeneralMultibrot.ActualDLMaximalPruning
public import GeneralMultibrot.ActualDLAttachedPetalSectors
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLAttachedPetalSectors
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualDLPruningSectorFamily
set_option maxHeartbeats 1600000

/-- The width set of genuine sectors pulled by depth t from finitely
many base sectors has finitely many values above any ε>0. -/
theorem actual_finite_pullback_width_values {d l:ℕ}(hd:2≤d)
    (w:Fin l→ℝ)(hw:∀j,0<w j∧w j<1):
    ∀ε>0,{r:ℝ|∃j:Fin l,∃t:ℕ,r=w j/(d:ℝ)^t∧ε≤r}.Finite:=by
  intro ε hε
  have hdR:0<(d:ℝ):=by positivity
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hd1)
  let V:=range (fun (j:Fin l×Fin N)=>w j.1/(d:ℝ)^j.2.val)
  apply (show V.Finite from finite_range (fun (j:Fin l×Fin N)=>w j.1/(d:ℝ)^j.2.val)).subset
  intro r hr
  obtain ⟨j,t,rfl,hrε⟩:=hr
  have ht:t<N:=by
    by_contra! h
    have hPow:((d:ℝ)⁻¹)^t≤((d:ℝ)⁻¹)^N:=
      pow_le_pow_of_le_one (inv_nonneg.mpr hdR.le) (inv_le_one_of_one_le₀ hd1.le) h
    have hle:w j/(d:ℝ)^t≤((d:ℝ)⁻¹)^t:=by
      rw[inv_pow,←one_div]
      exact div_le_div_of_nonneg_right (hw j).2.le (pow_nonneg hdR.le _)
    exact (not_lt_of_ge (hrε.trans (hle.trans hPow))) hN
  exact ⟨(j,⟨t,ht⟩),rfl⟩

/-- Exact physical sector representation of the actual selected
pruning, with the true width finite above all positive cutoffs. -/
theorem actual_DL_selected_tree_sector_family {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K E:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    (hEK:E⊆filledJuliaSet d c)(m i₀:ℕ):
    ∃ι:Type,∃R:ι→RaySector hd c,
      Tree G m i₀ E=E\⋃j:ι,(R j).reg∧
      ∀ε>0,{r:ℝ|∃j:ι,r=(R j).width∧ε≤r}.Finite:=by
  classical
  let f:=criticalIter d c
  let M:=G.M (base G)
  let T:=Tree G m i₀ E
  let L:(Fin d×ℕ×ℤ)→ℝ:=fun j=>(M.R j.1+(j.2.2:ℝ))/(d:ℝ)^j.2.1
  let R:(Fin d×ℕ×ℤ)→ℝ:=fun j=>(M.L j.1+1+(j.2.2:ℝ))/(d:ℝ)^j.2.1
  let P:(Fin d×ℕ×ℤ)→ℂ→Prop:=fun v x=>
    L v∈landingAngles d hd c x∧R v∈landingAngles d hd c x∧
    ∃k:ℕ,∃i:Fin n,i.val%m=i₀%m∧
      inside hd c x (L v) (R v)∩filledJuliaSet d c⊆
        (f^[k*m])⁻¹'(G.W i\(f^[i.val] ''K))
  let I:Type:={j:Fin d×ℕ×ℤ//∃x,P j x}
  choose x hx using fun j:I=>j.prop
  have hAngles(j:I):L j.val<R j.val∧R j.val<L j.val+1:=by
    dsimp[L,R]
    have hPos:0<(d:ℝ)^j.val.2.1:=by positivity
    have hOne:1≤(d:ℝ)^j.val.2.1:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    constructor
    · apply (div_lt_div_iff_of_pos_right hPos).2
      linarith [(M.pair_gap j.val.1).2]
    · have he:(M.L j.val.1+1+(j.val.2.2:ℝ))/(d:ℝ)^j.val.2.1-
          (M.R j.val.1+(j.val.2.2:ℝ))/(d:ℝ)^j.val.2.1=(M.L j.val.1+1-M.R j.val.1)/(d:ℝ)^j.val.2.1:=by ring
      linarith [he,(div_lt_one hPos).2 (show M.L j.val.1+1-M.R j.val.1<(d:ℝ)^j.val.2.1 by
        linarith[(M.pair_gap j.val.1).1.2.2.1])]
  let S:I→RaySector hd c:=fun j=>⟨x j,L j.val,R j.val,(hAngles j).1,(hAngles j).2,(hx j).1,(hx j).2.1⟩
  have hTE:T=E\⋃j:I,(S j).reg:=by
    ext z;constructor
    · intro hz
      refine ⟨hz.1,?_⟩
      intro he
      obtain ⟨j,hj⟩:=mem_iUnion.1 he
      obtain ⟨k,i,hi,hs⟩:=(hx j).2.2
      exact hz.2 k i hi (hs ⟨hj,hEK hz.1⟩)
    · intro hz
      refine ⟨hz.1,?_⟩
      intro k i hi h
      obtain ⟨j,t,l,w,hL,hR,hw,hSub⟩:=actual_bad_point_lift hc G (k:=k) (m:=m) (hEK hz.1) h
      let J:I:=⟨(j,t,l),⟨w,hL,hR,k,i,hi,hSub⟩⟩
      have he:x J=w:=tendsto_nhds_unique (hx J).1 hL
      refine hz.2 (mem_iUnion.2 ⟨J,?_⟩)
      simpa only [RaySector.reg,S,J,he,L,R] using hw
  let ω:Fin d→ℝ:=fun j=>M.L j+1-M.R j
  have hω:∀j,0<ω j∧ω j<1:=by
    intro j;dsimp[ω];exact ⟨by linarith[(M.pair_gap j).2],by linarith[(M.pair_gap j).1.2.2.1]⟩
  have hW(j:I):(S j).width=ω j.val.1/(d:ℝ)^j.val.2.1:=by
    dsimp[RaySector.width,S,ω,L,R];ring
  refine ⟨I,S,hTE,?_⟩
  intro ε hε
  exact (actual_finite_pullback_width_values hd ω hω ε hε).subset
    (fun r ⟨j,hr,hεr⟩=>⟨j.val.1,j.val.2.1,hr.trans (hW j),hεr⟩)

/-- The actual selected pruning preserves full outside one-sector
attachment once the actual coarse filled compact set has it. -/
theorem actual_DL_selected_tree_attached {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K E:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    (hEc:IsPreconnected E)(hEK:E⊆filledJuliaSet d c)(hAtt:Attached hd c E)
    {m i₀:ℕ}{e:ℂ}(he:e∈Tree G m i₀ E):
    Attached hd c (Tree G m i₀ E):=by
  obtain ⟨ι,R,hEq,hFinite⟩:=actual_DL_selected_tree_sector_family hc G hEK m i₀
  have he':e∈E\⋃j:ι,(R j).reg:=hEq ▸ he
  rw[hEq]
  exact actual_pruning_preserves_attached_sectors hc hEc hEK hAtt R hFinite he'.1
    (fun j hj=>he'.2 (mem_iUnion.2 ⟨j,hj⟩))

end GeneralMultibrot.ActualDLPruningSectorFamily
