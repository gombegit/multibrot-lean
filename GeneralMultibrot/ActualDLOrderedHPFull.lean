/-
Private general-degree Multibrot. Ordered actual half-plane quadrilateral.
Strengthens the checked CanonicalHPFourSides construction with full
real inverse labels and their strict order, for the DL embedded core.
-/
module
public import GeneralMultibrot.ActualDLOrderedHP
public import GeneralMultibrot.CanonicalBoundaryQUFull

@[expose] public section
open Set Filter Topology Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore
open CanonicalQuadIntegral (BoundaryQU BoundaryQUFull boundary_quadMap_full)
open FoliatedRectangleFlow (Bx)

/-- True two marked side inverse labels, one increasing, one
decreasing in the lower-line order. -/
structure OrderedHPRectangleFull (W a b c d:ℝ)(F G:ℂ→ℂ)(p q:ℝ→ℝ):Prop where
  rect:MarkedHPRectangle W (Ioo a b) (Ioo c d) F G
  p_mono:StrictMonoOn p (Ioo a b)
  q_anti:StrictAntiOn q (Ioo c d)
  p_maps:MapsTo p (Ioo a b) (Ioo 0 W)
  q_maps:MapsTo q (Ioo c d) (Ioo 0 W)
  bot:∀x∈Ioo a b,Tendsto G (𝓝[upperHP] (x:ℂ)) (𝓝 (p x:ℂ))
  top:∀x∈Ioo c d,Tendsto G (𝓝[upperHP] (x:ℂ)) (𝓝 ((q x:ℂ)+I))
  lowFull:∀x∈Ioo 0 W,∃a₀∈Ioo a b,Tendsto F (𝓝[Bx W] (x:ℂ)) (𝓝 (a₀:ℂ))
  highFull:∀x∈Ioo 0 W,∃b₀∈Ioo c d,Tendsto F (𝓝[Bx W] ((x:ℂ)+I)) (𝓝 (b₀:ℂ))

theorem actual_ordered_hp_four_sides_full {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hsep : d<a ∨ b<c) :
    ∃ W F G p₀ q₀,OrderedHPRectangleFull W a b c d F G p₀ q₀ := by
  let L := fun x : ℝ=>Real.log ((x-a)/(x-b))
  let C := L d
  let D := L c
  have hExt : ∀ x∈Icc c d,x<a ∨ b<x := fun x hx=>
    hsep.elim (fun h=>Or.inl (hx.2.trans_lt h)) (fun h=>Or.inr (h.trans_le hx.1))
  have hden : ∀ x∈Icc c d,x-b≠0 := fun x hx=>
    (hExt x hx).elim (fun h=>sub_ne_zero.mpr (h.trans hab).ne) (fun h=>sub_ne_zero.mpr h.ne')
  have hpos : ∀ x∈Icc c d,0<(x-a)/(x-b) := fun x hx=>exterior_ratio_pos hab (hExt x hx)
  have hAnti := exterior_ratio_anti hab hcd hsep
  have hL : ContinuousOn L (Icc c d) :=
    (((continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn hden).log (fun x hx=>(hpos x hx).ne'))
  have hCD : C<D := hAnti ⟨le_rfl,hcd.le⟩ ⟨hcd.le,le_rfl⟩ hcd
  obtain ⟨W,Φ,Ψ,p,q,BF⟩ := boundary_quadMap_full π C D Real.pi_pos hCD
  let B := BF.base
  let T := sl π  ∘  sm a b
  let V := sn a b  ∘  se π
  have Tm : MapsTo T upperHP (S π) := (sl_maps Real.pi_pos).comp (sm_maps hab)
  have Vm : MapsTo V (S π) upperHP := (sn_maps hab).comp (se_maps Real.pi_pos)
  have Td : DifferentiableOn ℂ T upperHP := (sl_diff π).comp (sm_diff a b) (sm_maps hab)
  have Vd : DifferentiableOn ℂ V (S π) := (sn_diff a b).comp (se_diff π).differentiableOn (se_maps Real.pi_pos)
  have TV : ∀ z∈S π,T (V z)=z := fun z hz=>by
    dsimp [T,V]
    rw [sm_sn hab (se_maps Real.pi_pos hz),sl_se Real.pi_pos hz]
  have VT : ∀ z∈upperHP,V (T z)=z := fun z hz=>by
    dsimp [T,V]
    rw [se_sl Real.pi_pos (sm_maps hab hz),sn_sm_general hab (sm_den hz)]
  let F := V  ∘  Φ
  let G := Ψ  ∘  T
  have hsmA (x : ℝ) (hx : x∈Ioo a b) :
      sm a b (x:ℂ)=((x-a)/(b-x):ℝ) := by dsimp [sm]; push_cast; rfl
  have hsmB (x : ℝ) (hx : x∈Icc c d) :
      sm a b (x:ℂ)=(-Real.exp (L x):ℝ) := by
    rw [show Real.exp (L x)=(x-a)/(x-b) from Real.exp_log (hpos x hx)]
    dsimp [sm]
    push_cast
    rw [show (b:ℂ)-x=-((x:ℂ)-b) by ring,div_neg]
  have hLogB (x : ℝ) (hx : x∈Icc c d) :
      Tendsto T (𝓝[upperHP] (x:ℂ)) (𝓝[S π] ((L x:ℂ)+π*I)) := by
    have hn : (b:ℂ)-x≠0 := by exact_mod_cast (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hden x hx))))
    have hs : ContinuousAt (sm a b) (x:ℂ) := by unfold sm; fun_prop (disch:=assumption)
    have hsm := hs.tendsto.mono_left (nhdsWithin_le_nhds (s:=upperHP))
    rw [hsmB x hx] at hsm
    have hsm' := tendsto_nhdsWithin_iff.mpr ⟨hsm,eventually_mem_nhdsWithin.mono
      (fun z hz=>sm_maps hab hz)⟩
    have hsl := (sl_neg_limit (h:=π) Real.pi_pos (Real.exp_pos (L x))).comp hsm'
    rw [div_self Real.pi_ne_zero,one_mul,Real.log_exp] at hsl
    exact tendsto_nhdsWithin_iff.mpr ⟨hsl,eventually_mem_nhdsWithin.mono (fun z hz=>Tm hz)⟩
  let L₀:=fun x:ℝ=>Real.log ((x-a)/(b-x))
  let p₀:=p ∘ L₀
  let q₀:=q ∘ L
  have hL₀:StrictMonoOn L₀ (Ioo a b):=by
    intro x hx y hy hxy
    have hpX:0<(x-a)/(b-x):=div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    apply Real.log_lt_log hpX
    rw [div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hxy)]
  have hLq(x:ℝ)(hx:x∈Ioo c d):L x∈Ioo C D:=
    ⟨hAnti (Ioo_subset_Icc_self hx) ⟨hcd.le,le_rfl⟩ hx.2,hAnti ⟨le_rfl,hcd.le⟩ (Ioo_subset_Icc_self hx) hx.1⟩
  refine ⟨W,F,G,p₀,q₀,⟨⟨B.quad.pos,Vd.comp B.quad.d B.quad.m,B.quad.d'.comp Td Tm,
    Vm.comp B.quad.m,B.quad.m'.comp Tm,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z hz; change Ψ (T (V (Φ z)))=z; rw [TV _ (B.quad.m hz),B.quad.l _ hz]
  · intro z hz; change V (Φ (Ψ (T z)))=z; rw [B.quad.r _ (Tm hz),VT _ hz]
  · intro s hs
    obtain ⟨x,hx⟩ := B.quad.start s hs
    let E := Real.exp x
    have hE : 0<E := Real.exp_pos _
    let v := (b*E+a)/(E+1)
    have hv : v∈Ioo a b := by
      dsimp [v]
      constructor
      · rw [lt_div_iff₀ (by linarith)]
        nlinarith [mul_pos hE (sub_pos.mpr hab)]
      · rw [div_lt_iff₀ (by linarith)]
        linarith
    have hxe : se π (x:ℂ)=E := by
      change exp (π*(x:ℂ)/π)=E
      have hp : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
      rw [show (π*(x:ℂ)/π:ℂ)=(x:ℂ) by field_simp,← ofReal_exp]
    have h1 := (se_diff π).continuous.continuousAt.tendsto.comp hx
    rw [hxe] at h1
    have hn : (E:ℂ)+1≠0 := by exact_mod_cast (show E+1≠0 by linarith)
    have hc : ContinuousAt (sn a b) (E:ℂ) := by unfold sn;fun_prop (disch:=assumption)
    have he : sn a b (E:ℂ)=(v:ℂ) := by dsimp [sn,v];push_cast;rfl
    have h := hc.tendsto.comp h1
    rw [he] at h
    exact ⟨v,hv,h⟩
  · intro s hs
    obtain ⟨x,hx,hlim⟩ := B.quad.fin s hs
    obtain ⟨v,hv,he⟩ := isPreconnected_Icc.intermediate_value
      (right_mem_Icc.mpr hcd.le) (left_mem_Icc.mpr hcd.le) hL ⟨hx.1.le,hx.2.le⟩
    have hv' : v∈Ioo c d := by
      refine ⟨lt_of_le_of_ne hv.1 ?_,lt_of_le_of_ne hv.2 ?_⟩
      · intro he'; rw [← he'] at he; exact hx.2.ne he.symm
      · intro he'; rw [he'] at he; exact hx.1.ne he
    have hxe : se π ((x:ℂ)+π*I)=(-Real.exp x:ℝ) := by
      have e := exp_up Real.pi_pos x
      rw [show π*x/π=x by field_simp] at e
      exact e
    have hm : sm a b (v:ℂ)=(-Real.exp x:ℝ) := by rw [hsmB v hv,he]
    have hn : (b:ℂ)-v≠0 := by exact_mod_cast (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hden v hv))))
    have hm1 : sm a b (v:ℂ)+1≠0 := by
      rw [show sm a b (v:ℂ)+1=((b:ℂ)-a)/(b-v) by dsimp [sm];field_simp [hn];ring]
      exact div_ne_zero (by exact_mod_cast (sub_pos.mpr hab).ne') hn
    have hc : ContinuousAt (sn a b) (sm a b (v:ℂ)) := by unfold sn;fun_prop (disch:=assumption)
    have h1 := (se_diff π).continuous.continuousAt.tendsto.comp hlim
    rw [hxe,← hm] at h1
    have h2 := hc.tendsto.comp h1
    rw [sn_sm_general hab hn] at h2
    exact ⟨v,hv',h2⟩
  · exact fun _ hx _ hy hxy=>B.p_mono (hL₀ hx hy hxy)
  · intro x hx y hy hxy
    exact B.q_mono (hLq y hy) (hLq x hx) (hAnti (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
  · intro x hx;exact B.p_maps (mem_univ _)
  · intro x hx;exact B.q_maps (hLq x hx)
  · intro x hx
    have hn : (b:ℂ)-x≠0 := by exact_mod_cast (sub_pos.mpr hx.2).ne'
    have hs : ContinuousAt (sm a b) (x:ℂ) := by unfold sm;fun_prop (disch:=assumption)
    have h := hs.tendsto.mono_left (nhdsWithin_le_nhds (s:=upperHP))
    rw [hsmA x hx] at h
    have hp : 0<(x-a)/(b-x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hsl := (sl_pos_limit (h:=π) hp).comp h
    let y := Real.log ((x-a)/(b-x))
    have he : ((π/π*Real.log ((x-a)/(b-x)):ℝ):ℂ)=(y:ℂ) := by dsimp [y];rw [div_self Real.pi_ne_zero,one_mul]
    rw [he] at hsl
    have hsl' : Tendsto T (𝓝[upperHP] (x:ℂ)) (𝓝[S π] (y:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsl,eventually_mem_nhdsWithin.mono (fun z hz=>Tm hz)⟩
    exact (B.p_limit y).comp hsl'
  · intro x hx
    have hx' : x∈Icc c d := ⟨hx.1.le,hx.2.le⟩
    have hLx : L x∈Ioo C D := ⟨hAnti hx' ⟨hcd.le,le_rfl⟩ hx.2,hAnti ⟨le_rfl,hcd.le⟩ hx' hx.1⟩
    exact (B.q_limit (L x) hLx).comp (hLogB x hx')

  · intro s hs
    obtain ⟨x,hx⟩ := BF.lowForward s hs
    let E := Real.exp x
    have hE : 0<E := Real.exp_pos _
    let v := (b*E+a)/(E+1)
    have hv : v∈Ioo a b := by
      dsimp [v]
      constructor
      · rw [lt_div_iff₀ (by linarith)]
        nlinarith [mul_pos hE (sub_pos.mpr hab)]
      · rw [div_lt_iff₀ (by linarith)]
        linarith
    have hxe : se π (x:ℂ)=E := by
      change exp (π*(x:ℂ)/π)=E
      have hp : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
      rw [show (π*(x:ℂ)/π:ℂ)=(x:ℂ) by field_simp,← ofReal_exp]
    have h1 := (se_diff π).continuous.continuousAt.tendsto.comp hx
    rw [hxe] at h1
    have hn : (E:ℂ)+1≠0 := by exact_mod_cast (show E+1≠0 by linarith)
    have hc : ContinuousAt (sn a b) (E:ℂ) := by unfold sn;fun_prop (disch:=assumption)
    have he : sn a b (E:ℂ)=(v:ℂ) := by dsimp [sn,v];push_cast;rfl
    have h := hc.tendsto.comp h1
    rw [he] at h
    exact ⟨v,hv,h⟩
  · intro s hs
    obtain ⟨x,hx,hlim⟩ := BF.highForward s hs
    obtain ⟨v,hv,he⟩ := isPreconnected_Icc.intermediate_value
      (right_mem_Icc.mpr hcd.le) (left_mem_Icc.mpr hcd.le) hL ⟨hx.1.le,hx.2.le⟩
    have hv' : v∈Ioo c d := by
      refine ⟨lt_of_le_of_ne hv.1 ?_,lt_of_le_of_ne hv.2 ?_⟩
      · intro he'; rw [← he'] at he; exact hx.2.ne he.symm
      · intro he'; rw [he'] at he; exact hx.1.ne he
    have hxe : se π ((x:ℂ)+π*I)=(-Real.exp x:ℝ) := by
      have e := exp_up Real.pi_pos x
      rw [show π*x/π=x by field_simp] at e
      exact e
    have hm : sm a b (v:ℂ)=(-Real.exp x:ℝ) := by rw [hsmB v hv,he]
    have hn : (b:ℂ)-v≠0 := by exact_mod_cast (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (hden v hv))))
    have hm1 : sm a b (v:ℂ)+1≠0 := by
      rw [show sm a b (v:ℂ)+1=((b:ℂ)-a)/(b-v) by dsimp [sm];field_simp [hn];ring]
      exact div_ne_zero (by exact_mod_cast (sub_pos.mpr hab).ne') hn
    have hc : ContinuousAt (sn a b) (sm a b (v:ℂ)) := by unfold sn;fun_prop (disch:=assumption)
    have h1 := (se_diff π).continuous.continuousAt.tendsto.comp hlim
    rw [hxe,← hm] at h1
    have h2 := hc.tendsto.comp h1
    rw [sn_sm_general hab hn] at h2
    exact ⟨v,hv',h2⟩

end GeneralMultibrot.CanonicalIdeal
