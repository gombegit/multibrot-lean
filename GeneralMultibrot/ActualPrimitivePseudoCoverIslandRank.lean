/- Exact independent actual component rank and local coset fiber bound. -/
/- A finite actual covering over nested marked collars.  Genuine
deformation into the small collar transports the rank, and actual
path lifting transports the degree within each large component.
The total degree of the covering is not used as the component
degree. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFiniteFactorCover
public import GeneralMultibrot.RoutePunctC
public import GeneralMultibrot.RoutePunctB
public import Mathlib.Topology.LocalAtTarget
@[expose] public section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval
open GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
namespace GeneralMultibrot.ActualPrimitivePseudoCoverIslandRank
set_option maxHeartbeats 1700000
variable {X S:Type}[TopologicalSpace X][TopologicalSpace S]
variable {G:S→X}(hG:IsCoveringMap G)
variable {small large:Set X}

include hG in
theorem component_fiber_transport {a b:X}(γ:Path a b){x:S}
    (hγ:∀t,γ t∈large)
    (z:G ⁻¹' {a})(hz:z.val∈connectedComponentIn (G ⁻¹' large) x):
    (fiberTransport hG (Path.Homotopic.Quotient.mk γ) z).val∈
      connectedComponentIn (G ⁻¹' large) x:=by
  let L:=hG.liftPath γ.toContinuousMap z.val (γ.source.trans z.property.symm)
  have hL(t:unitInterval):G (L t)=γ t:=congrFun (hG.liftPath_lifts γ.toContinuousMap z.val (γ.source.trans z.property.symm)) t
  have hL0:L 0=z.val:=hG.liftPath_zero _ _ _
  have hL1:L 1=(fiberTransport hG (Path.Homotopic.Quotient.mk γ) z).val:=
    (hG.coe_monodromy_mk γ z).symm
  have hRan:range L⊆G ⁻¹' large:=by
    rintro _ ⟨t,rfl⟩
    change G (L t)∈large
    rw [hL]
    exact hγ t
  have hC:L 1∈connectedComponentIn (G ⁻¹' large) z.val:=
    (isPreconnected_range L.continuous).subset_connectedComponentIn ⟨0,hL0⟩ hRan ⟨1,rfl⟩
  rw [connectedComponentIn_eq hz]
  exact hL1 ▸ hC

include hG in
/-- Exact fiber transport within a true covering component; one
base-point bound is a bound at every point of that component. -/
theorem component_fiber_bound [PathConnectedSpace large] {b:X}(hb:b∈large)
    {x:S}{D:ℕ}(hD:(connectedComponentIn (G ⁻¹' large) x∩G ⁻¹' {b}).encard≤D):
    ∀ a:X,(connectedComponentIn (G ⁻¹' large) x∩G ⁻¹' {a}).encard≤D:=by
  intro a
  by_cases ha:a∈large
  · let δ:Path (⟨a,ha⟩:large) ⟨b,hb⟩:=(PathConnectedSpace.joined _ _).somePath
    let γ:Path a b:=δ.map continuous_subtype_val
    let e:↥(connectedComponentIn (G ⁻¹' large) x∩G ⁻¹' {a})→
      ↥(connectedComponentIn (G ⁻¹' large) x∩G ⁻¹' {b}):=fun z=>
        let w:=fiberTransport hG (Path.Homotopic.Quotient.mk γ) ⟨z.val,z.property.2⟩
        ⟨w.val,component_fiber_transport hG γ (fun t=>(δ t).property) ⟨z.val,z.property.2⟩ z.property.1,w.property⟩
    have he:Injective e:=by
      intro z w heq
      apply Subtype.ext
      have ht: (fiberTransport hG (Path.Homotopic.Quotient.mk γ)) ⟨z.val,z.property.2⟩=
          (fiberTransport hG (Path.Homotopic.Quotient.mk γ)) ⟨w.val,w.property.2⟩:=
        Subtype.ext (congrArg (fun v:↥(connectedComponentIn (G ⁻¹' large) x∩G ⁻¹' {b})=>v.val) heq)
      exact congrArg (fun v:↥(G ⁻¹' {a})=>v.val) ((fiberTransport hG (Path.Homotopic.Quotient.mk γ)).injective ht)
    exact (ENat.card_le_card_of_injective he).trans hD
  · have he:connectedComponentIn (G ⁻¹' large) x∩G ⁻¹' {a}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.2
      intro z hz
      have hz':G z∈large:=(connectedComponentIn_subset (G ⁻¹' large) x) hz.1
      have hza:G z=a:=hz.2
      exact ha (hza ▸ hz')
    rw [he,encard_empty]
    exact bot_le

/-- The full physical homotopy into the fine collar transfers the
ground rank to the larger collar. No deformation fixing the
basepoint is required. -/
theorem enlarged_rank (hsub:small⊆large)
    (H:C(unitInterval×large,X))(h0:∀x:large,H (0,x)=x.val)
    (hInto:∀s x,H (s,x)∈large)(h1:∀x,H (1,x)∈small)
    {q:ℕ}(hL:Gen q small):Gen q large:=by
  haveI:PathConnectedSpace small:=hL.1
  obtain ⟨x⟩:Nonempty small:=inferInstance
  letI:Nonempty large:=⟨⟨x.val,hsub x.property⟩⟩
  let f:C(small,large):=⟨inclusion hsub,continuous_inclusion hsub⟩
  let g:C(large,small):=⟨fun x=>⟨H (1,x),h1 x⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let F:(f.comp g).Homotopy (.id large):=
    {toContinuousMap:=⟨fun w=>⟨H (σ w.1,w.2),hInto _ _⟩,
      (H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
     map_zero_left:=fun x=>Subtype.ext (by simp [f,g])
     map_one_left:=fun x=>Subtype.ext (by simpa using h0 x)}
  exact gen_htpy f g F hL

variable [LocallyPathConnectedSpace X][T2Space X][T2Space S]

include hG in
/-- Restriction to a true enlarged covering component. Closedness
relative to the preimage gives properness, and openness gives local
homeomorphism. -/
theorem actual_component_cover (hLarge:IsOpen large)(hProper:IsProperMap G)
    (hFin:∀x:X,(G ⁻¹' {x}).Finite){x:S}(hx:G x∈large):
    let Jc:=connectedComponentIn (G ⁻¹' large) x
    IsCoveringMap (fun z:Jc=>(⟨G z.val,connectedComponentIn_subset (G ⁻¹' large) x z.property⟩:large)):=by
  letI:LocallyPathConnectedSpace S:=hG.isLocalHomeomorph.locallyPathConnectedSpace
  let V:=G ⁻¹' large
  let Jc:=connectedComponentIn V x
  let hIV:Jc⊆V:=connectedComponentIn_subset _ _
  have hIo:IsOpen Jc:=(hLarge.preimage hG.continuous).connectedComponentIn
  let f:V→large:=large.restrictPreimage G
  have hf:IsCoveringMap f:=hG.restrictPreimage large
  have hfPr:IsProperMap f:=hProper.restrictPreimage large
  let e:Jc→V:=inclusion hIV
  have heO:IsOpenEmbedding e:=
    IsOpenEmbedding.of_comp e (hLarge.preimage hG.continuous).isOpenEmbedding_subtypeVal
      hIo.isOpenEmbedding_subtypeVal
  have heC:IsClosed (range e):=by
    have he:range e=Subtype.val ⁻¹' Jc:=by
      ext z
      constructor
      · rintro ⟨y,rfl⟩;exact y.property
      · intro hz;exact ⟨⟨z.val,hz⟩,rfl⟩
    rw [he]
    change IsClosed (Subtype.val ⁻¹' connectedComponentIn V x : Set V)
    rw [connectedComponentIn_eq_image (show x∈V from hx),preimage_image_eq _ Subtype.val_injective]
    exact isClosed_connectedComponent
  have heE:IsEmbedding e:=heO.isEmbedding
  have hePr:IsProperMap e:=(show IsClosedEmbedding e from ⟨heE,heC⟩).isProperMap
  have hR:IsProperMap (f∘e):=hfPr.comp hePr
  have hLH:IsLocalHomeomorph (f∘e):=hf.isLocalHomeomorph.comp heO.isLocalHomeomorph
  have hFR(y:large):((f∘e)⁻¹'{y}).Finite:=by
    refine ((hFin y.val).preimage Subtype.val_injective.injOn).subset ?_
    intro z hz
    exact congrArg Subtype.val hz
  exact isCoveringMap_iff_isCoveringMapOn_univ.2
    (hR.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _=>hFR y) hLH.isLocalHomeomorphOn)

include hG in
theorem actual_component_rank (hLarge:IsOpen large)(hProper:IsProperMap G)
    (hFin:∀x:X,(G ⁻¹' {x}).Finite){x:S}(hx:G x∈large){q D:ℕ}
    (hL:Gen q large)(hD:∀y:X,(connectedComponentIn (G ⁻¹' large) x∩G ⁻¹' {y}).encard≤D):
    Gen (D*q) (connectedComponentIn (G ⁻¹' large) x):=by
  letI:LocallyPathConnectedSpace S:=hG.isLocalHomeomorph.locallyPathConnectedSpace
  let Jc:=connectedComponentIn (G ⁻¹' large) x
  have hIo:IsOpen Jc:=(hLarge.preimage hG.continuous).connectedComponentIn
  letI:PathConnectedSpace Jc:=isPathConnected_iff_pathConnectedSpace.1
    (hIo.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.2 (show x∈G ⁻¹'large from hx)))
  let f:Jc→large:=fun z=>⟨G z.val,connectedComponentIn_subset (G ⁻¹' large) x z.property⟩
  have hf:IsCoveringMap f:=actual_component_cover hG hLarge hProper hFin hx
  refine gen_cover hf hL ?_
  intro y
  calc
    (f ⁻¹' {y}).encard=(((↑):Jc→S) '' (f ⁻¹' {y})).encard:=(Subtype.val_injective.encard_image _).symm
    _≤D:=(encard_le_encard (by rintro _ ⟨z,hz,rfl⟩;exact ⟨z.property,congrArg Subtype.val hz⟩)).trans (hD y.val)
/-- A genuine marked fiber in one coset has at most the cardinal of
the actual local monodromy group.  The ambient group may be much
larger. -/
theorem component_coset_fiber_bound {A:Type}[Group A]
    (M L:Subgroup A)[Finite L](g:M){b:X}{Jc:Set S}
    (e:M≃↥(G ⁻¹' {b}))
    (hCos:∀g':M,(e g').val∈Jc→∃η∈L,g'.val=η*g.val):
    (Jc∩G ⁻¹' {b}).encard≤Nat.card L:=by
  let v:↥(Jc∩G ⁻¹' {b})→M:=fun z=>e.symm ⟨z.val,z.property.2⟩
  have hv:Injective v:=by
    intro z w he
    apply Subtype.ext
    exact congrArg (fun a:↥(G ⁻¹' {b})=>a.val) (e.symm.injective he)
  have hV(z:↥(Jc∩G ⁻¹' {b})):(e (v z)).val∈Jc:=by
    change (e (e.symm ⟨z.val,z.property.2⟩)).val∈Jc
    rw [Equiv.apply_symm_apply]
    exact z.property.1
  let j:↥(Jc∩G ⁻¹' {b})→L:=fun z=>⟨(hCos (v z) (hV z)).choose,(hCos (v z) (hV z)).choose_spec.1⟩
  have hj(z:↥(Jc∩G ⁻¹' {b})):(v z).val=(j z).val*g.val:=
    (hCos (v z) (hV z)).choose_spec.2
  have hInj:Injective j:=by
    intro z w he
    apply hv
    apply Subtype.ext
    rw [hj,hj,he]
  change ENat.card ↥(Jc∩G ⁻¹' {b})≤(Nat.card L:ℕ∞)
  rw [←ENat.card_eq_coe_natCard]
  exact ENat.card_le_card_of_injective hInj
end GeneralMultibrot.ActualPrimitivePseudoCoverIslandRank
