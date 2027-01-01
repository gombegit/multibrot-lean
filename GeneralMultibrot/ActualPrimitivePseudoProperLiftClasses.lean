/- Genuine proper-arc class census for the actual corrected finite
cover. Lifts are complete and the starting component is the true
marked physical inverse disk, not an arbitrary finite sheet bound. -/
module
public import GeneralMultibrot.PrimitiveProperHomotopyTails
public import GeneralMultibrot.ActualPrimitivePseudoDiskFibers
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open GeneralMultibrot GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoDiskFibers
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitivePseudoCoreParts
namespace GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
set_option autoImplicit false
set_option maxHeartbeats 3900000

lemma choose_low_time {r s:ℝ}(hr:0<r)(hs:0<s):∃t:J,(t:ℝ)<r∧(t:ℝ)<s:=by
  let ε:=min r s
  let t:J:=⟨min 1 ε/2,by positivity,by have h:=min_le_left (1:ℝ) ε;linarith⟩
  have h:(t:ℝ)<ε:=by
    change min 1 ε/2<ε
    have he:0<ε:=lt_min hr hs
    have hm:=min_le_right (1:ℝ) ε
    linarith
  exact ⟨t,h.trans_le (min_le_left _ _),h.trans_le (min_le_right _ _)⟩

/-- Properness of the lifted homotopy follows from compact images of
compact source sets and closedness of their inverse images. No
unproved properness of a noncompact lift. -/
theorem actual_proper_cover_homotopy_lift {X Y:Type}[TopologicalSpace X][T2Space X][CompactlyCoherentSpace X][TopologicalSpace Y]
    {π:X→Y}(cov:IsCoveringMap π){β:J→X}(hβ:Continuous β)
    {F:unitInterval×J→Y}(hF:IsProperMap F)(h0:∀t,F (0,t)=π (β t)):
    ∃G:unitInterval×J→X,IsProperMap G∧(∀t,G (0,t)=β t)∧∀s t,π (G (s,t))=F (s,t):=by
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace unitInterval:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace unitInterval:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=cov.existsUnique_continuousMap_lifts ⟨F,hF.continuous⟩ (0,t₀) (β t₀) (h0 t₀).symm
  have hp:IsProperMap G:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨G.continuous,fun K hK=>?_⟩
    have hComp:=hF.isCompact_preimage (hK.image cov.continuous)
    exact hComp.of_isClosed_subset (hK.isClosed.preimage G.continuous) (fun x hx=>⟨G x,hx,congrFun hG x⟩)
  let f:C(J,Y):=⟨fun t=>F (0,t),hF.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let B:C(J,X):=⟨β,hβ⟩
  let A:C(J,X):=⟨fun t=>G (0,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨L,⟨hL0,hL⟩,hUniq⟩:=cov.existsUnique_continuousMap_lifts f t₀ (β t₀) (h0 t₀).symm
  have hA:A=L:=hUniq A ⟨hG0,by funext t;exact congrFun hG (0,t)⟩
  have hB:B=L:=hUniq B ⟨rfl,by funext t;exact (h0 t).symm⟩
  have he:A=B:=hA.trans hB.symm
  exact ⟨G,hp,fun t=>congrArg (fun q:C(J,X)=>q t) he,fun s t=>congrFun hG (s,t)⟩

variable {d p n:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}
local notation "F₀" => (criticalIter d c∘φ)^[n]
abbrev pseudoSource (V:Set ℂ):Set ℂ:=F₀ ⁻¹' V
def pseudoProjection (V:Set ℂ):pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V→V:=fun z=>⟨F₀ z,z.2⟩

/-- Actual source disk degree bounds all distinct proper arc classes
projecting to the same given physical target path. The distinctness
condition says two different classes cannot be properly homotopic
to one common physical path. The low-start conditions are actual
open marked collar conditions, not combinatorial sheet labels. -/
theorem actual_pseudo_degree_bounds_proper_arc_classes {ι Λ:Type}
    (hd:2≤d){β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)
    (V:Set ℂ)(hV:V⊆(actualPseudoValues (criticalIter d c∘φ) n)ᶜ)
    (i:ZMod p)(x:ℂ)(hx:x∈M.pre n i)
    (O:ι→Set V)(hO:∀j,IsOpen (O j))(hSep:Pairwise (Disjoint on O))
    (K:Set V)(hK:IsCompact K)(hCover:Kᶜ⊆⋃j,O j)(e:ι)
    (hE:∀z∈O e,(z:ℂ)∈M.B i)
    (α:J→V)(hα:Continuous α)
    (β:Λ→J→pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V)
    (hβ:∀j,Continuous (β j))
    (hProj:∀j,PHom (pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V∘β j) α)
    (hStart:∀j:Λ,∃r>0,∀t:J,(t:ℝ)<r→
      (β j t:ℂ)∈connectedComponentIn (M.pre n i) x∧
      pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V (β j t)∈O e)
    (hαlow:∃r>0,∀t:J,(t:ℝ)<r→(α t:ℂ)∈M.B i)
    (hDistinct:Pairwise fun j k=>¬∃γ:J→pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V,PHom (β j) γ∧PHom (β k) γ):
    Finite Λ∧Nat.card Λ≤(M.actualTower hd).deg d n ⟨_,⟨i,x,hx,rfl⟩⟩:=by
  let X:=pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V
  let π:=pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V
  let U:=connectedComponentIn (M.pre n i) x
  have cov:IsCoveringMap π:=((actual_pseudo_regular_cover (by omega:0<d) hQC M.φ0 n).mono hV).isCoveringMap_restrictPreimage
  obtain ⟨r,hr,hrLow⟩:=hαlow
  obtain ⟨t₀,ht₀,_⟩:=choose_low_time hr (show 0<(1:ℝ) by norm_num)
  let T:Set J:={t| (t:ℝ)<r}
  have hTc:IsPreconnected T:=by
    rw [←IsInducing.subtypeVal.isPreconnected_image]
    have he:Subtype.val '' T=Ioo 0 (min 1 r):=by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩;exact ⟨t.2.1,lt_min t.2.2 ht⟩
      · intro hz;exact ⟨⟨z,hz.1,hz.2.trans_le (min_le_left _ _)⟩,hz.2.trans_le (min_le_right _ _),rfl⟩
    rw [he];exact isPreconnected_Ioo
  have hEx(j:Λ):∃γ:C(J,X),PHom (β j) γ∧π∘γ=α∧(γ t₀:ℂ)∈U:=by
    obtain ⟨F,hF,hF0,hF1⟩:=hProj j
    have hp0(t:J):F (0,t)=π (β j t):=hF0 t
    obtain ⟨G,hG,hG0,hGE⟩:=actual_proper_cover_homotopy_lift cov (hβ j) hF hp0
    let γ:C(J,X):=⟨fun t=>G (1,t),hG.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hγ:π∘γ=α:=by funext t;exact (hGE 1 t).trans (hF1 t)
    obtain ⟨s,hs,hsLow⟩:=hStart j
    obtain ⟨δ,hδ,hFLow⟩:=proper_uniform_low O hO hSep hK hCover hF e
      ⟨s,hs,fun t ht=>by rw [hp0];exact (hsLow t ht).2⟩
    obtain ⟨t₁,h₁,h₂⟩:=choose_low_time (lt_min hs hδ) hr
    have hβU:(G (0,t₁):ℂ)∈U:=by rw [hG0];exact (hsLow t₁ (h₁.trans_le (min_le_left _ _))).1
    let l:unitInterval→ℂ:=fun v=>G (v,t₁)
    have hlc:Continuous l:=(hG.continuous.comp (continuous_id.prodMk continuous_const)).subtype_val
    have hlm:MapsTo l univ (M.pre n i):=by
      intro v hv
      have he:=hE (F (v,t₁)) (hFLow v t₁ (h₁.trans_le (min_le_right _ _)))
      change F₀ (G (v,t₁):ℂ)∈M.B i
      rw [show F₀ (G (v,t₁):ℂ)=(F (v,t₁):ℂ) from congrArg Subtype.val (hGE v t₁)]
      exact he
    have hpre:IsPreconnected (l '' (univ:Set unitInterval)):=isPreconnected_univ.image _ hlc.continuousOn
    have hL:=hpre.subset_connectedComponentIn (mem_image_of_mem l (mem_univ (0:unitInterval))) hlm.image_subset
    have hUeq:U=connectedComponentIn (M.pre n i) (l 0):=connectedComponentIn_eq hβU
    have hγ1:(γ t₁:ℂ)∈U:=hUeq.symm ▸ hL (mem_image_of_mem l (mem_univ (1:unitInterval)))
    have hγm:MapsTo (fun t:J=>(γ t:ℂ)) T (M.pre n i):=by
      intro t ht
      change F₀ (γ t:ℂ)∈M.B i
      rw [show F₀ (γ t:ℂ)=(α t:ℂ) from congrArg Subtype.val (congrFun hγ t)]
      exact hrLow t ht
    have hGpre:=hTc.image (fun t:J=>(γ t:ℂ)) γ.continuous.subtype_val.continuousOn
    have hSub:=hGpre.subset_connectedComponentIn (mem_image_of_mem _ (show t₁∈T from h₂)) hγm.image_subset
    have hγUeq:U=connectedComponentIn (M.pre n i) (γ t₁:ℂ):=connectedComponentIn_eq hγ1
    exact ⟨γ,⟨G,hG,hG0,fun t=>rfl⟩,hγ,hγUeq.symm ▸ hSub (mem_image_of_mem _ (show t₀∈T from ht₀))⟩
  choose γ hHom hγ hγ0 using hEx
  let S:={z:ℂ|z∈U∧F₀ z=(α t₀:ℂ)}
  let Q:Λ→S:=fun j=>⟨γ j t₀,hγ0 j,congrArg Subtype.val (congrFun (hγ j) t₀)⟩
  have hQi:Injective Q:=by
    intro j k he
    have hPt:γ j t₀=γ k t₀:=Subtype.ext (congrArg (fun z:S=>z.val) he)
    letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
    letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
    obtain ⟨L,⟨hL0,hL⟩,hUniq⟩:=cov.existsUnique_continuousMap_lifts ⟨α,hα⟩ t₀ (γ j t₀)
      (congrFun (hγ j) t₀)
    have hj:γ j=L:=hUniq _ ⟨rfl,hγ j⟩
    have hk:γ k=L:=hUniq _ ⟨hPt.symm,hγ k⟩
    by_contra hne
    exact hDistinct hne ⟨L, hj ▸ hHom j,hk ▸ hHom k⟩
  have hSf:S.Finite:=(actual_pseudo_finite_for_parts (c:=c) (φ:=φ) (by omega:0<d) n (finite_singleton (α t₀:ℂ))).subset (fun z hz=>by change F₀ z=(α t₀:ℂ);exact hz.2)
  letI:Finite S:=hSf.to_subtype
  haveI:Finite Λ:=Finite.of_injective Q hQi
  have hCard:=actual_marked_regular_component_fiber M hd n i x hx (hrLow t₀ ht₀)
    (hV (α t₀).2)
  exact ⟨inferInstance,(Nat.card_le_card_of_injective Q hQi).trans_eq hCard⟩

end GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
