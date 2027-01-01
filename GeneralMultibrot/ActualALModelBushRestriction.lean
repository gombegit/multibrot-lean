/-
Private general-degree Multibrot AL3.0. The smaller actual
LittleReturn of degree d contains exactly the selected old
one-step inverse bush. The WHOLE relative inverse image of
the old bush is compact, connected and isolated in the
global physical preimage. Removing it gives the genuine
noncritical proper covering, with exact degree d, needed
to construct the actual base model filled subrestrictions.
-/
module
public import GeneralMultibrot.ActualALSmallLittleReturn
public import GeneralMultibrot.ActualFilledFineCover
public import GeneralMultibrot.ActualPreimageFullness
public import GeneralMultibrot.ActualLittleConnected

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualStripFilledProper
noncomputable section
namespace GeneralMultibrot.ActualALModelBushRestriction
set_option maxHeartbeats 2200000

/-- Actual one-step compact bush, no extra connected component
or relative critical-degree assumption. Its closed boundary
is separated from the original physical model equipotential
by the true LittleReturn frontier condition. -/
theorem actual_AL_model_bush_component {d n:ℕ}(hd:2≤d)(hn:0<n){c a:ℂ}
    (R:LittleReturn d c n)(J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈R.U,J (((criticalIter d c)^[n]) z)=criticalIter d a (J z))
    {B:Set ℂ}(hBc:IsCompact B)(hBconn:IsPreconnected B)(hBf:IsPreconnected Bᶜ)
    (hBn:B.Nontrivial)(hB:B⊆littleFill R)(h0:(0:ℂ)∈B)
    (hFB:MapsTo ((criticalIter d c)^[n]) B B):
    let F:ℂ→ℂ:=(criticalIter d c)^[n]
    let K:=connectedComponentIn (F ⁻¹'B) 0
    K=R.U∩F ⁻¹'B∧IsCompact K∧IsPreconnected K∧IsPreconnected Kᶜ∧K.Nontrivial∧
      B⊆K∧K⊆R.U∧MapsTo F K B:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let K:=connectedComponentIn (F ⁻¹'B) 0
  have hFc:=return_continuous d c n
  have hFo:=iterate_isOpenMap hd c n
  have hBU:B⊆R.U:=hB.trans (littleFill_subset_U R)
  have hBV:B⊆R.V:=hBU.trans (subset_closure.trans R.closureIn)
  have hClo:closure R.U∩F ⁻¹'B⊆R.U:=by
    intro z hz
    by_contra he
    have hFr:z∈frontier R.U:=by rw [R.Uopen.frontier_eq];exact ⟨hz.1,he⟩
    exact R.frontierAvoid _ hFr (hBV hz.2)
  have hComp:IsCompact (R.U∩F ⁻¹'B):=by
    have he:R.U∩F ⁻¹'B=closure R.U∩F ⁻¹'B:=
      subset_antisymm (inter_subset_inter_left _ subset_closure) (fun z hz=>⟨hClo hz,hz.2⟩)
    rw [he]
    exact R.compactClosure.inter_right (hBc.isClosed.preimage hFc)
  have hF0:F 0∈B:=hFB h0
  have hU0:0∈R.U:=hBU h0
  have hUnique:∀z∈R.U,F z=F 0→z=0:=by
    intro z hz he
    have h:J (F z)=criticalIter d a (J z):=hConj _ hz
    have h0eq:J (F 0)=criticalIter d a (J 0):=hConj _ hU0
    rw [he,h0eq,hJ0] at h
    change (0:ℂ)^d+a=(J z)^d+a at h
    rw [zero_pow (show d≠0 by omega)] at h
    have hZ:(J z)^d=0:=by linear_combination -h
    have hJz:J z=0:=by by_contra he;exact pow_ne_zero d he hZ
    exact J.injective (hJz.trans hJ0.symm)
  have hConn:IsPreconnected (R.U∩F ⁻¹'B):=
    compact_preimage_connected_of_one_fiber hFc hFo R.Uopen hBconn hComp hU0 hF0 hUnique
  have hSub:K⊆R.U:=by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset R.Uopen
      ⟨0,mem_connectedComponentIn hF0,hU0⟩
    exact (inter_subset_inter_right _ (connectedComponentIn_subset _ _)).trans hClo
  have hEq:K=R.U∩F ⁻¹'B:=subset_antisymm
    (fun z hz=>⟨hSub hz,connectedComponentIn_subset _ _ hz⟩)
    (hConn.subset_connectedComponentIn ⟨hU0,hF0⟩ inter_subset_right)
  have hKc:IsCompact K:=hEq.symm ▸ hComp
  have hKf:=compact_preimage_component_full hFc hFo hBc hBf hKc.isBounded
  have hBK:B⊆K:=fun z hz=>hEq.symm ▸ ⟨hBU hz,hFB hz⟩
  have hKconn:IsPreconnected K:=by rw [hEq];exact hConn
  exact ⟨hEq,hKc,hKconn,hKf,hBn.mono hBK,hBK,hSub,connectedComponentIn_subset _ _⟩

/-- Actual noncritical covering for the entire relative inverse
bush complement in the smaller physical PL model. No assumption
that the global iterate has only degree d or only one critical
value in the plane. -/
theorem actual_AL_model_bush_cover {d n:ℕ}(hd:2≤d)(hn:0<n){c a:ℂ}
    (R:LittleReturn d c n)(J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈R.U,J (((criticalIter d c)^[n]) z)=criticalIter d a (J z))
    {B:Set ℂ}(hBc:IsCompact B)(hBconn:IsPreconnected B)(hBf:IsPreconnected Bᶜ)
    (hBn:B.Nontrivial)(hB:B⊆littleFill R)(h0:(0:ℂ)∈B)
    (hFB:MapsTo ((criticalIter d c)^[n]) B B)
    (hProp:IsProperMap R.maps.restrict)
    (hCount:∀w∈R.V,J w≠a→{z:ℂ|z∈R.U∧((criticalIter d c)^[n]) z=w}.ncard=d):
    let F:ℂ→ℂ:=(criticalIter d c)^[n]
    let K:=connectedComponentIn (F ⁻¹'B) 0
    ∃ M:MapsTo F (R.U\K) (R.V\B),IsCoveringMap M.restrict∧
      (∀z∈R.U\K,deriv F z≠0)∧
      ∀w∈R.V\B,{z:ℂ|z∈R.U\K∧F z=w}.ncard=d:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let K:=connectedComponentIn (F ⁻¹'B) 0
  obtain ⟨hEq,hKc,_,_,_,hBK,hKU,_⟩:=actual_AL_model_bush_component hd hn R J hJ0 hConj hBc hBconn hBf hBn hB h0 hFB
  change K=R.U∩F ⁻¹'B at hEq
  change IsCompact K at hKc
  change B⊆K at hBK
  have hXD:R.U\K=R.U∩F ⁻¹'(R.V\B):=by
    rw [hEq]
    ext z;constructor
    · rintro ⟨hz,hn⟩
      exact ⟨hz,R.maps hz,fun h=>hn ⟨hz,h⟩⟩
    · rintro ⟨hz,hy,hBz⟩
      exact ⟨hz,fun he=>hBz he.2⟩
  have hX:IsOpen (R.U\K):=R.Uopen.sdiff hKc.isClosed
  have hY:IsOpen (R.V\B):=R.Vopen.sdiff hBc.isClosed
  let X:Set ℂ:=R.U\K
  let Y:Set ℂ:=R.V\B
  let M:MapsTo F X Y:=fun z hz=>by
    change z∈R.U\K at hz
    rw [hXD] at hz
    exact hz.2
  let f:X→Y:=M.restrict
  have hFd:Differentiable ℂ F:=iterate_holo d c n
  have hFn:∀z∈R.U\K,deriv F z≠0:=fun z hz=>R.noncritical _ hz.1 (fun he=>hz.2 (he.symm ▸ hBK h0))
  have hLoc:IsLocalHomeomorph f:=local_homeo_of_nonzero_deriv hX hY hFd.differentiableOn M hFn
  have hProper:IsProperMap f:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨(hFd.continuous.comp continuous_subtype_val).subtype_mk _,?_⟩
    intro L hL
    let D:Set R.V:=(fun y:Y=>(⟨y.1,y.2.1⟩:R.V)) '' L
    have hD:IsCompact D:=hL.image (continuous_subtype_val.subtype_mk _)
    have hPre:=hProp.isCompact_preimage hD
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he:((↑):X→ℂ) '' (f ⁻¹'L)=((↑):R.U→ℂ) '' (R.maps.restrict ⁻¹'D):=by
      ext z;constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x.1,x.2.1⟩,⟨f x,hx,rfl⟩,rfl⟩
      · rintro ⟨x,⟨y,hy,he⟩,rfl⟩
        have he':y.1=F x.1:=congrArg Subtype.val he
        let q:X:=⟨x.1,by
          change (x:ℂ)∈R.U\K
          rw [hXD]
          exact ⟨x.2,(show F x.1∈R.V\B from he' ▸ y.2)⟩⟩
        exact ⟨q,show f q∈L from (show y=f q from Subtype.ext he') ▸ hy,rfl⟩
    rw [he]
    exact hPre.image continuous_subtype_val
  have hFin:∀y∈(univ:Set Y),(f ⁻¹'{y}).Finite:=by
    intro y hy
    have hK:=hProper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hK.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun x hx=>?_))
    obtain ⟨φ,hφ,h⟩:=hLoc x
    exact ⟨φ,hφ,h.symm⟩
  have hCov:IsCoveringMap f:=by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    exact hProper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hFin
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hLoc).mono (subset_univ _))
  refine ⟨M,hCov,hFn,?_⟩
  intro w hw
  have hFa:J (F 0)=a:=by
    change J (((criticalIter d c)^[n]) 0)=a
    rw [hConj _ (littleFill_subset_U R (hB h0)),hJ0,criticalIter_zero (by omega :0<d)]
  have hWa:J w≠a:=by
    intro he
    have hW:w=F 0:=J.injective (he.trans hFa.symm)
    exact hw.2 (by rw [hW];exact hFB h0)
  have hFib:{z:ℂ|z∈R.U\K∧F z=w}={z:ℂ|z∈R.U∧F z=w}:=by
    ext z;constructor
    · exact fun hz=>⟨hz.1.1,hz.2⟩
    · rintro ⟨hz,he⟩
      refine ⟨⟨hz,?_⟩,he⟩
      intro hk
      change z∈K at hk
      rw [hEq] at hk
      have hzB:F z∈B:=hk.2
      exact hw.2 (he ▸ hzB)
  rw [hFib]
  exact hCount w hw.1 hWa

end GeneralMultibrot.ActualALModelBushRestriction
