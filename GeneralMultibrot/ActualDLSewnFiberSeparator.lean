/- A genuine sewn punctured surface embeds in the pullback
cover determined by the finite old-hole clamp. The second
coordinate is produced by actual covering homotopy lifting
outside the filled cap and the true embedded physical chart
inside. It separates all fibers of the sewn projection. -/
module
public import GeneralMultibrot.ActualDLFilledExteriorLift
public import GeneralMultibrot.ActualDLFiniteOldHoleClamp
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function unitInterval
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLFilledExteriorLift
open GeneralMultibrot.ActualDLFiniteOldHoleClamp
namespace GeneralMultibrot.ActualDLSewnFiberSeparator
set_option maxHeartbeats 2600000

/-- The actual immersed physical projection has no new younger
hole preimages outside its old compact cap. -/
theorem actual_sewn_refined_projection {p:ℕ}{V L:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hKV:∀j,K j⊆V)(hL:L⊆⋃j,K j)
    (A:FilledEnd (V\⋃j,K j) (K i)):
    let X:=A.D\A.H ''(K i∩L)
    MapsTo A.Q X (V\L):=by
  dsimp only
  intro z hz
  by_cases hzC:z∈A.C
  · obtain ⟨w,hw,rfl⟩:z∈A.H ''K i:=A.HC.symm ▸ hzC
    rw[show A.Q (A.H w)=w from A.QH (A.KV hw)]
    exact ⟨hKV i hw,fun he=>hz.2 (mem_image_of_mem _ ⟨hw,he⟩)⟩
  · have he:=A.exterior ⟨hz.1,hzC⟩
    exact ⟨he.1,fun h=>he.2 (hL h)⟩

theorem actual_sewn_refined_fiber_separator {p:ℕ}{V L:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hV:IsOpen V)(hKV:∀j,K j⊆V)(hK:∀j,IsCompact (K j))(hL:L⊆⋃j,K j)(hLc:IsCompact L)
    (A:FilledEnd (V\⋃j,K j) (K i))(C:OldClamp V L K)(hCap:closure (C.D i)⊆A.V):
    let X:=A.D\A.H ''(K i∩L)
    let Y:=V\⋃j,K j
    ∃ L₀:C(X,↥(A.D\A.C)),
      (∀z:X,A.Q (L₀ z)=C.r (A.Q z))∧
      ∀z w:X,A.Q z=A.Q w→L₀ z=L₀ w→z=w:=by
  classical
  let X:=A.D\A.H ''(K i∩L)
  let Y:=V\⋃j,K j
  let W:=A.D\A.C
  let π:W→Y:=fun z=>⟨A.Q z,A.exterior z.2⟩
  have hQm:MapsTo A.Q X (V\L):=actual_sewn_refined_projection i hKV hL A
  have hYo:IsOpen Y:=hV.sdiff (isCompact_iUnion hK).isClosed
  obtain ⟨G,hG0,hGE,hSep⟩:=actual_filled_exterior_homotopy A hYo C.hom C.zero
  change ∀t:I,∀z:W,π (G (t,z))=C.hom (t,π z) at hGE
  have hEmbed:∀w:ℂ,w∈A.V→w∈Y→A.H w∈W:=by
    intro w hwV hwY
    refine ⟨A.HV (mem_image_of_mem _ hwV),?_⟩
    intro h
    obtain ⟨z,hz,he⟩:A.H w∈A.H ''K i:=A.HC.symm ▸ h
    exact hwY.2 (mem_iUnion.2 ⟨i,A.H.injective he ▸ hz⟩)
  let e(i':Y)(h:i'.val∈A.V):W:=⟨A.H i',hEmbed i' h i'.2⟩
  have hLocal(z:Y)(hz:(z:ℂ)∈closure (C.D i)) (t:I):
      G (t,e z (hCap hz))=e (C.hom (t,z)) (hCap (C.hcap i t z hz)):=by
    let u:I→W:=fun t=>G (t,e z (hCap hz))
    let v:I→W:=fun t=>e (C.hom (t,z)) (hCap (C.hcap i t z hz))
    have hu:Continuous u:=G.continuous.comp (continuous_id.prodMk continuous_const)
    have hv:Continuous v:= (A.H.continuous.comp (continuous_subtype_val.comp
      (C.hom.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk _
    have he0:π (e z (hCap hz))=z:=Subtype.ext (A.QH (hCap hz))
    have hE:π∘u=π∘v:=by
      funext t
      change π (G (t,e z (hCap hz)))=π (e (C.hom (t,z)) (hCap (C.hcap i t z hz)))
      rw[hGE,he0]
      apply Subtype.ext
      exact (A.QH (hCap (C.hcap i t z hz))).symm
    have hzero:u 0=v 0:=by
      change G (0,e z (hCap hz))=e (C.hom (0,z)) (hCap (C.hcap i 0 z hz))
      rw[hG0]
      apply Subtype.ext
      exact congrArg A.H (congrArg Subtype.val (C.zero z)).symm
    exact congrFun ((T2Space.isSeparatedMap π).eq_of_comp_eq
      (actual_filled_projection_locally_injective A) hu hv hE 0 hzero) t
  have hXW(z:X)(hz:z.val∉A.C):z.val∈W:=⟨z.2.1,hz⟩
  have hCA(z:X)(hz:z.val∈A.C):A.Q z∈closure (C.D i):=
    subset_closure (C.KD i (A.Qcap.mapsTo hz))
  have hCapVal(z:X)(hz:z.val∈A.C):A.H (C.r (A.Q z))∈W:=
    hEmbed _ (hCap (C.cap i _ ⟨hCA z hz,(hQm z.2).2⟩)) (C.maps (hQm z.2))
  let L₀:X→W:=fun z=>if hz:z.val∈A.C then ⟨A.H (C.r (A.Q z)),hCapVal z hz⟩
    else G (1,⟨z,hXW z hz⟩)
  have hLE(z:X):A.Q (L₀ z)=C.r (A.Q z):=by
    dsimp[L₀];split_ifs with hz
    · exact A.QH (hCap (C.cap i _ ⟨hCA z hz,(hQm z.2).2⟩))
    · exact (congrArg Subtype.val (hGE 1 ⟨z,hXW z hz⟩)).trans (C.one _)
  have hSame(z:X)(hz:z.val∈A.H ''C.D i):(L₀ z:ℂ)=A.H (C.r (A.Q z)):=by
    by_cases hzC:z.val∈A.C
    · simp[L₀,hzC]
    · obtain ⟨w,hw,he⟩:=hz
      have hwV:=hCap (subset_closure hw)
      have hQz:A.Q z=w:=by rw[←he];exact A.QH hwV
      have hwY:w∈Y:=hQz ▸ A.exterior (hXW z hzC)
      let w':Y:=⟨w,hwY⟩
      have he':(⟨z,hXW z hzC⟩:W)=e w' hwV:=Subtype.ext he.symm
      have hLoc:=congrArg Subtype.val (hLocal w' (subset_closure hw) 1)
      dsimp[L₀];rw[dif_neg hzC,he']
      change (G (1,e w' hwV):ℂ)=A.H (C.r (A.Q z))
      rw[hQz]
      exact hLoc.trans (congrArg A.H (C.one w'))
  have hLc₀:Continuous (fun z:X=>A.H (C.r (A.Q z))):=
    A.H.continuous.comp (C.continuous.comp_continuous
      (A.Qdiff.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.2.1)) (fun z=>hQm z.2))
  have hLo:IsOpen (Subtype.val⁻¹'(A.H ''C.D i):Set X):=(A.H.isOpenMap _ (C.Do i)).preimage continuous_subtype_val
  have hLc:Continuous L₀:=by
    apply continuous_induced_rng.2
    change Continuous (fun z:X=>(L₀ z:ℂ))
    rw[continuous_iff_continuousAt]
    intro z
    by_cases hz:z.val∈A.C
    · have hz':z.val∈A.H ''C.D i:=image_mono (C.KD i) (A.HC.symm ▸ hz)
      have hev:∀ᶠ w:X in 𝓝 z,(w:ℂ)∈A.H ''C.D i:=hLo.mem_nhds hz'
      exact hLc₀.continuousAt.congr (hev.mono fun w hw=>(hSame w hw).symm)
    · let O:Set X:=Subtype.val⁻¹'A.Cᶜ
      have hO:IsOpen O:=A.Ccompact.isClosed.isOpen_compl.preimage continuous_subtype_val
      have hOn:ContinuousOn (fun x:X=>(L₀ x:ℂ)) O:=by
        rw[continuousOn_iff_continuous_restrict]
        let j:O→W:=fun x=>⟨x.val.val,hXW x.val x.2⟩
        have hj:Continuous j:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        exact (continuous_subtype_val.comp (G.continuous.comp (continuous_const.prodMk hj))).congr
          (fun x=>by dsimp[L₀,j];rw[dif_neg x.2])
      exact hOn.continuousAt (hO.mem_nhds hz)
  refine ⟨⟨L₀,hLc⟩,hLE,?_⟩
  intro z w heQ heL
  by_cases hz:z.val∈A.C
  · have hw:w.val∈A.C:=by
      by_contra h
      exact (A.exterior (hXW w h)).2 (mem_iUnion.2 ⟨i,heQ ▸ A.Qcap.mapsTo hz⟩)
    exact Subtype.ext (A.Qcap.injOn hz hw heQ)
  · have hw:w.val∉A.C:=fun h=>(A.exterior (hXW z hz)).2 (mem_iUnion.2 ⟨i,heQ.symm ▸ A.Qcap.mapsTo h⟩)
    have hG: G (1,⟨z,hXW z hz⟩)=G (1,⟨w,hXW w hw⟩):=by
      change L₀ z=L₀ w at heL
      simpa only[L₀,dif_neg hz,dif_neg hw] using heL
    exact Subtype.ext (congrArg (fun z:W=>(z:ℂ)) (hSep _ _ (Subtype.ext heQ) hG))

end GeneralMultibrot.ActualDLSewnFiberSeparator
