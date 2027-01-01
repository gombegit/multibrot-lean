/-
A complete selected first-lag leaf has a genuine compact
terminal at EVERY earlier prefix time. Therefore a failed
second-sewn continuation must escape the earlier ORIGINAL
filled disk under its true univalent embedding. If its
intermediate physical endpoint is in the refined complement,
lift the entire remaining closed path through the actual
universal exterior covering and cyclic quotient: no escape.
If the earlier projected lift had a compact cluster in its
filled cap, univalence and exact cap surjectivity contradict
escape. A cluster in the earlier exterior forces the
intermediate endpoint into the refined complement, already
excluded. No bound on the whole lagged cap degree/width.
Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnCompleteEndpoints
public import GeneralMultibrot.ActualDLFilledExteriorLift
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLFilledExteriorLift
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- If the projected path has a literal continuous terminal in
the true physical exterior, the sewn lift itself has a terminal
inside its domain. Lift the remaining actual CLOSED segment on
the universal strip, then descend through the genuine annular
quotient; no unproved global sewn projection properness. -/
theorem actual_filled_exterior_closed_tail {Y K:Set ℂ}(C:FilledEnd Y K)
    (hY:IsOpen Y)(hYK:Disjoint Y K)
    {g w:ℝ→ℂ}(gc:ContinuousOn g Ipar)(gm:MapsTo g Ipar C.D)
    (wc:ContinuousOn w (Icc (0:ℝ) 1))(hW:w 1∈Y)
    (hEq:∀t∈Ipar,C.Q (g t)=w t):
    ∃z∈C.D,Tendsto g (𝓝[<] (1:ℝ)) (𝓝 z):=by
  have hFilt:𝓝[<] (1:ℝ)≤𝓝[Icc (0:ℝ) 1] 1:=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1))).mono fun t ht=>⟨ht.1.le,ht.2.le⟩))
  have hLim:Tendsto w (𝓝[<] (1:ℝ)) (𝓝 (w 1)):=
    (wc (1:ℝ) (by norm_num)).mono_left hFilt
  obtain ⟨a,ha,hNear⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (hLim.eventually (hY.mem_nhds hW))
  let t₀:ℝ:=(max a 0+1)/2
  have htA:max a 0<1:=max_lt ha zero_lt_one
  have ht0:t₀∈Ipar:=by dsimp[t₀];constructor <;> linarith [le_max_right a 0]
  have htA':a<t₀:=by dsimp[t₀];linarith [le_max_left a (0:ℝ)]
  have hTail:∀t∈Icc t₀ 1,w t∈Y:=by
    intro t ht
    by_cases he:t=1
    · simpa [he] using hW
    · exact hNear ⟨htA'.trans_le ht.1,lt_of_le_of_ne ht.2 he⟩
  have hC0:g t₀∈C.D\C.C:=by
    refine ⟨gm ht0,?_⟩
    intro h
    have hy:C.Q (g t₀)∈Y:=by
      rw [hEq _ ht0]
      exact hTail _ ⟨le_rfl,ht0.2.le⟩
    exact disjoint_left.1 hYK hy (C.Qcap.mapsTo h)
  obtain ⟨qm,hQ,hRel⟩:=actual_filled_outer_strip_quotient C
  obtain ⟨u₀,hu₀⟩:=hQ.surjective (⟨g t₀,hC0⟩:↥(C.D\C.C))
  let D:=Icc t₀ (1:ℝ)
  let a₀:D:=⟨t₀,le_rfl,ht0.2.le⟩
  haveI:ContractibleSpace D:=(convex_Icc t₀ (1:ℝ)).contractibleSpace ⟨t₀,le_rfl,ht0.2.le⟩
  haveI:LocallyPathConnectedSpace D:=(convex_Icc t₀ (1:ℝ)).locallyPathConnectedSpace
  have hSub:D⊆Icc (0:ℝ) 1:=fun t ht=>⟨ht0.1.le.trans ht.1,ht.2⟩
  let p:C(D,Y):=⟨fun t=>⟨w t,hTail _ t.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp (wc.mono hSub)).subtype_mk _⟩
  let Qm : S C.h → ↥(C.D\C.C) := qm.restrict
  let proj : S C.h → Y := C.U.af.maps.restrict
  have hStart:proj u₀=p a₀:=by
    apply Subtype.ext
    change C.P u₀=w t₀
    rw [←hRel _ u₀.2]
    have he:((Qm u₀):↥(C.D\C.C)).val=g t₀:=congrArg Subtype.val hu₀
    change C.Q ((Qm u₀):↥(C.D\C.C)).val=w t₀
    rw [he,hEq _ ht0]
  obtain ⟨U,⟨hU0,hU⟩,_⟩:=(C.U.af.actual_cover hY).existsUnique_continuousMap_lifts p a₀ u₀ hStart
  let Z:C(D,↥(C.D\C.C)):=⟨Qm∘U,hQ.continuous.comp U.continuous⟩
  let b:ℝ→ℂ:=fun t=>Z (projIcc t₀ 1 ht0.2.le t)
  have bc:Continuous b:=continuous_subtypeVal.comp (Z.continuous.comp continuous_projIcc)
  have bD:∀t:ℝ,b t∈C.D:=fun t=>(Z (projIcc t₀ 1 ht0.2.le t)).2.1
  have hZ(t:D):C.Q (Z t)=w t:=by
    change C.Q (Qm (U t))=w t
    exact (hRel _ (U t).2).trans (congrArg Subtype.val (congrFun hU t))
  have bW:∀t∈D,C.Q (b t)=w t:=by
    intro t ht
    dsimp [b]
    rw [projIcc_of_mem _ ht]
    exact hZ ⟨t,ht⟩
  have b0:b t₀=g t₀:=by
    change (Z (projIcc t₀ 1 ht0.2.le t₀):ℂ)=g t₀
    rw [projIcc_of_mem _ (show t₀∈D from a₀.2)]
    change ((Qm (U a₀)):↥(C.D\C.C)).val=g t₀
    rw [hU0]
    exact congrArg Subtype.val hu₀
  have hTailSub:Ico t₀ (1:ℝ)⊆Ipar:=fun t ht=>⟨ht0.1.trans_le ht.1,ht.2⟩
  have hSame:∀t∈Ico t₀ (1:ℝ),g t=b t:=
    local_lift_eq (convex_Ico t₀ (1:ℝ)).isPreconnected (gc.mono hTailSub) bc.continuousOn
      (fun t ht=>actual_regular_near_injection C.Dopen C.Qdiff C.Qregular _ (gm (hTailSub ht)))
      (fun t ht=>(hEq t (hTailSub ht)).trans (bW t ⟨ht.1,ht.2.le⟩).symm)
      ⟨le_rfl,ht0.2⟩ b0.symm
  refine ⟨b 1,bD 1,?_⟩
  exact (bc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT ht0.2)).mono fun t ht=>(hSame t ⟨ht.1.le,ht.2⟩).symm)

/-- Compact escape forbids a terminal in the actual open source
domain. A small compact closed ball, not a singleton, is used. -/
theorem actual_escape_no_interior_limit {D:Set ℂ}(hD:IsOpen D){g:ℝ→ℂ}{z:ℂ}
    (hz:z∈D)(hLim:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 z))
    (hEscape:∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉C):False:=by
  obtain ⟨ε,hε,hB⟩:=Metric.isOpen_iff.mp hD z hz
  let B:=closedBall z (ε/2)
  have hBD:B⊆D:=(closedBall_subset_ball (half_lt_self hε)).trans hB
  have hNear:B∈𝓝 z:=closedBall_mem_nhds _ (half_pos hε)
  obtain ⟨t,ht,hnot⟩:=((hLim.eventually hNear).and (hEscape B (isCompact_closedBall _ _) hBD)).exists
  exact hnot ht

/-- True selected complete first-lag source leaf implies each
escaping second-sewn prefix has its earlier original projection
escape all compact subsets of A₀.D. This uses exact cap
surjectivity and actual exterior continuation, not the false
assertion for arbitrary (possibly escaping first-lag) paths. -/
theorem actual_double_sewn_escape_maps_to_original
    {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}(hB:B⊆K i∩L)
    (hLK:L⊆⋃j,K j)(hL:IsCompact L)(hKi:IsCompact (K i))
    {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
    {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I₀:NestedInclusion R T}
    {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
    {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I₀ C}
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    (P:SelectedLaggedPrefix R T I₀ C A)(F:LiteralSecondPrefix P)
    (hEsc:∀D:Set ℂ,IsCompact D→D⊆C.D→∀ᶠ t:ℝ in 𝓝[<] 1,F.L.g t∉D):
    ∀D:Set ℂ,IsCompact D→D⊆A₀.D→∀ᶠ t:ℝ in 𝓝[<] 1,E.G (F.L.g t)∉D:=by
  let X:=R.D\R.H ''(K i∩L)
  let w:ℝ→ℂ:=fun t=>P.v (F.L.τ*t)
  have hAffine:MapsTo (fun t:ℝ=>F.L.τ*t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1):=by
    intro t ht
    exact ⟨mul_nonneg F.L.τpos.le ht.1,(mul_le_mul_of_nonneg_left ht.2 F.L.τpos.le).trans
      (by simpa using F.L.τle.trans P.hs.2.le)⟩
  have wc:ContinuousOn w (Icc (0:ℝ) 1):=P.vc.comp (by fun_prop) hAffine
  have wD:∀t∈Icc (0:ℝ) 1,w t∈R.D:=P.vm.comp hAffine
  have hW1:w 1∈R.D:=wD _ (by norm_num)
  have hFilt:𝓝[<] (1:ℝ)≤𝓝[Icc (0:ℝ) 1] 1:=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1))).mono fun t ht=>⟨ht.1.le,ht.2.le⟩))
  have hwL:Tendsto w (𝓝[<] (1:ℝ)) (𝓝 (w 1)):=(wc _ (by norm_num)).mono_left hFilt
  have hXo:IsOpen X:=R.Dopen.sdiff ((hKi.inter_right hL.isClosed).image R.H.continuous).isClosed
  have hXK:Disjoint X (R.H ''B):=disjoint_left.mpr fun z hz hzB=>hz.2 (image_mono hB hzB)
  have hNoX:w 1∉X:=by
    intro hX
    obtain ⟨z,hz,hL⟩:=actual_filled_exterior_closed_tail C hXo hXK
      F.L.gd.continuousOn F.L.gm wc hX F.physical
    exact actual_escape_no_interior_limit C.Dopen hz hL hEsc
  have hInTran:w 1∈R.H ''(K i∩L):=by
    by_contra h
    exact hNoX ⟨hW1,h⟩
  obtain ⟨a,ha,he⟩:=hInTran
  have hPhys:R.Q (w 1)=a:=by rw[←he];exact R.QH (R.KV ha.1)
  intro D hDc hD
  by_contra! hNot
  obtain ⟨z,hz,hCl⟩:=hDc.exists_mapClusterPt_of_frequently (l:=𝓝[<] (1:ℝ)) (f:=E.G∘F.L.g) hNot
  have hzD:=hD hz
  have hClP:=MapClusterPt.continuousAt_comp (A₀.Qdiff.continuousOn.continuousAt (A₀.Dopen.mem_nhds hzD)) hCl
  have hL:Tendsto (A₀.Q∘E.G∘F.L.g) (𝓝[<] (1:ℝ)) (𝓝 a):=by
    have hQ:=((R.Qdiff.continuousOn.continuousAt (R.Dopen.mem_nhds hW1)).tendsto.comp hwL)
    rw [hPhys] at hQ
    apply hQ.congr'
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change R.Q (w t)=A₀.Q (E.G (F.L.g t))
    rw [E.proj _ (F.L.gm ht),F.physical _ ht]
  have hzP:A₀.Q z=a:=eq_of_nhds_neBot (hClP.clusterPt.mono hL)
  have hzC:z∈A₀.C:=by
    by_contra hn
    have hY:=A₀.exterior ⟨hzD,hn⟩
    rw [hzP] at hY
    exact hY.2 ha.2
  obtain ⟨b,hb,heB⟩:=A₀.HC.symm ▸ hzC
  let z₀:=C.H (R.H b)
  have hz₀C:z₀∈C.C:=C.HC ▸ mem_image_of_mem _ (mem_image_of_mem _ hb)
  have hz₀D:z₀∈C.D:=C.CD hz₀C
  have hG0:E.G z₀=z:=(E.cap _ hb).trans heB
  obtain ⟨ε,hε,hBall⟩:=Metric.isOpen_iff.mp C.Dopen z₀ hz₀D
  let O:=ball z₀ (ε/2)
  have hOD:O⊆C.D:=(ball_subset_ball (half_le_self hε.le)).trans hBall
  let Bc:=closedBall z₀ (ε/2)
  have hBD:Bc⊆C.D:=(closedBall_subset_ball (half_lt_self hε)).trans hBall
  have hOb:IsOpen (E.G ''O):=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (E.Gd.mono hOD) (E.Gi.mono hOD)
  have hzO:z∈E.G ''O:=⟨z₀,mem_ball_self (half_pos hε),hG0⟩
  obtain ⟨t,htO,htI,htNo⟩:=((hCl.frequently (hOb.mem_nhds hzO)).and_eventually
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1))).and (hEsc Bc (isCompact_closedBall _ _) hBD))).exists
  obtain ⟨w₀,hw₀,he₀⟩:=htO
  have hEq:F.L.g t=w₀:=E.Gi (F.L.gm htI) (hOD hw₀) he₀.symm
  exact htNo (hEq.symm ▸ ball_subset_closedBall hw₀)

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
