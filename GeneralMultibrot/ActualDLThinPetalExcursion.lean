/-
A whole-bush side excursion is an excursion over a side of ONE
actual constituent inverse petal. The proof is by boundary
bumping after deleting one physical contact, then finite union
of closed petals. No artificial overlap graph, no assumption
of locally connected Julia sets.
-/
module
public import GeneralMultibrot.ActualDLFatThinEndpointGeometry
public import GeneralMultibrot.ActualDLClipAttachment
public import GeneralMultibrot.ActualDLPreimageAttachment
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLFatThinEndpointGeometry GeneralMultibrot.ActualDLClipAttachment
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPreimageAttachment
namespace GeneralMultibrot.ActualDLThinPetalExcursion
set_option maxHeartbeats 1700000

/-- The closure of the genuine outside component through z bumps
the sole attaching vertex of the true physical ray sector and
contains no other point of the obstacle. -/
theorem actual_outside_component_sole_contact {d:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d){T K:Set ℂ}(hT:IsCompact T)(hTp:IsPreconnected T)
    (hTG:T⊆filledJuliaSet d c)(hK:IsCompact K)(hKT:K⊆T)
    (R:RaySector hd c)(hx:R.x∈K)(hDis:Disjoint K R.reg)(hCl:closure R.reg∩K={R.x})
    {z:ℂ}(hz:z∈T\K)(hzR:z∈R.reg):
    let C:=connectedComponentIn (T\K) z
    C⊆R.reg∧closure C⊆T∧IsPreconnected (closure C)∧z∈closure C∧closure C∩K={R.x}:=by
  let C:=connectedComponentIn (T\K) z
  have hC:C⊆T\K:=connectedComponentIn_subset _ _
  have hCp:IsPreconnected C:=isPreconnected_connectedComponentIn
  have hzC:z∈C:=mem_connectedComponentIn hz
  have hCR:C⊆R.reg:=actual_connected_material_in_sector hc R hCp (fun w hw=>hTG (hC hw).1)
    (fun he=>(hC he).2 hx) hzC hzR
  have hCT:closure C⊆T:=closure_minimal (hC.trans diff_subset) hT.isClosed
  have hIn:closure C∩K⊆{R.x}:=fun w hw=>hCl ▸ ⟨closure_mono hCR hw.1,hw.2⟩
  obtain ⟨v,hv⟩:=actual_compact_component_bumps hT hTp hK ⟨R.x,hx⟩ hKT hz
  have he:v=R.x:=mem_singleton_iff.1 (hIn hv)
  have hxC:R.x∈closure C∩K:=he ▸ hv
  exact ⟨hCR,hCT,hCp.closure,subset_closure hzC,subset_antisymm hIn (singleton_subset_iff.2 hxC)⟩

/-- One actual constituent petal has two different physical
attachment vertices for a genuine whole-bush excursion. It is
enough that the full bush is a connected finite union of compact
petals and that all individual petals have actual outside ray
attachments. No pairwise intersection hypothesis is necessary. -/
theorem actual_one_petal_distinct_excursion_contacts {d:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈multibrotSet d){T W:Set ℂ}(hT:IsCompact T)(hTp:IsPreconnected T)
    (hTG:T⊆filledJuliaSet d c)(hW:IsCompact W)(hWp:IsPreconnected W)(hWT:W⊆T)
    {ι:Type*}[Finite ι](K:ι→Set ℂ)(hKC:∀i,IsCompact (K i))
    (hUnion:W=⋃i,K i)(hAtt:∀i,AttachedMarked hd c a (K i))
    (S T':RaySector hd c)(hS:S.x∈W)(hT':T'.x∈W)(hNe:S.x≠T'.x)
    (hSD:Disjoint W S.reg)(hTD:Disjoint W T'.reg)
    (hSC:closure S.reg∩W={S.x})(hTC:closure T'.reg∩W={T'.x})
    {x y:ℂ}(hx:x∈T\W)(hy:y∈T\W)(hxS:x∈S.reg)(hyT:y∈T'.reg):
    ∃i:ι,∃P Q:RaySector hd c,P.x=S.x∧P.x≠Q.x∧P.x∈K i∧Q.x∈K i∧
      x∈P.reg∧y∈Q.reg∧Disjoint (K i) P.reg∧Disjoint (K i) Q.reg∧
      closure P.reg∩K i={P.x}∧closure Q.reg∩K i={Q.x}:=by
  let C:=connectedComponentIn (W\{S.x}) T'.x
  have hqx:T'.x∈W\{S.x}:=⟨hT',Ne.symm hNe⟩
  have hqC:T'.x∈C:=mem_connectedComponentIn hqx
  have hCW:C⊆W\{S.x}:=connectedComponentIn_subset _ _
  have hCp:IsPreconnected C:=isPreconnected_connectedComponentIn
  obtain ⟨z,hz⟩:=actual_compact_component_bumps hW hWp (isCompact_singleton (x:=S.x))
    (singleton_nonempty _) (singleton_subset_iff.2 hS) hqx
  change z∈closure C∩{S.x} at hz
  have hpC:S.x∈closure C:=(mem_singleton_iff.1 hz.2) ▸ hz.1
  have hEq:C=⋃i,C∩K i:=by
    refine subset_antisymm ?_ ?_
    · intro z hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 (hUnion ▸ (hCW hz).1)
      exact mem_iUnion.2 ⟨i,hz,hi⟩
    · intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact hi.1
  have hClEq:closure C=⋃i,closure (C∩K i):=
    (congrArg closure hEq).trans (closure_iUnion_of_finite (fun i=>C∩K i))
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hClEq ▸ hpC)
  have hpK:S.x∈K i:=closure_minimal inter_subset_right (hKC i).isClosed hi
  obtain ⟨r,hr⟩:=closure_nonempty_iff.1 ⟨_,hi⟩
  have hKW:K i⊆W:=fun z hz=>hUnion.symm ▸ mem_iUnion.2 ⟨i,hz⟩
  let Cx:=connectedComponentIn (T\W) x
  let Cy:=connectedComponentIn (T\W) y
  have hX:=actual_outside_component_sole_contact hc hT hTp hTG hW hWT S hS hSD hSC hx hxS
  have hY:=actual_outside_component_sole_contact hc hT hTp hTG hW hWT T' hT' hTD hTC hy hyT
  have hpX:S.x∈closure Cx:=(hX.2.2.2.2.symm ▸ mem_singleton _).1
  have hqY:T'.x∈closure Cy:=(hY.2.2.2.2.symm ▸ mem_singleton _).1
  obtain ⟨P,hP,_,hxP,hPD,hPC⟩:=hAtt i x ⟨hTG hx.1,fun h=>hx.2 (hKW h)⟩
  obtain ⟨Q,hQ,_,hyQ,hQD,hQC⟩:=hAtt i y ⟨hTG hy.1,fun h=>hy.2 (hKW h)⟩
  have hCXW:Cx⊆T\W:=connectedComponentIn_subset _ _
  have hCP:Cx⊆P.reg:=actual_connected_material_in_sector hc P isPreconnected_connectedComponentIn
    (fun z hz=>hTG (hCXW hz).1) (fun he=>(hCXW he).2 (hKW hP)) (mem_connectedComponentIn hx) hxP
  have hPX:P.x=S.x:=(mem_singleton_iff.1 (hPC ▸ (show S.x∈closure P.reg∩K i from
    ⟨closure_mono hCP hpX,hpK⟩))).symm
  have hPY:P.x≠Q.x:=by
    intro he
    have hQp:Q.x=S.x:=he.symm.trans hPX
    have hZp:IsPreconnected (C∪closure Cy):=hCp.union T'.x hqC hqY hY.2.2.1
    have hZG:C∪closure Cy⊆filledJuliaSet d c:=union_subset (fun z hz=>hTG (hWT (hCW hz).1)) (hY.2.1.trans hTG)
    have hNo:Q.x∉C∪closure Cy:=by
      rw[hQp]
      rintro (h|h)
      · exact (hCW h).2 (mem_singleton _)
      · have h':S.x∈closure Cy∩W:=⟨h,hS⟩
        exact hNe (mem_singleton_iff.1 (hY.2.2.2.2 ▸ h'))
    have hInside:C∪closure Cy⊆Q.reg:=actual_connected_material_in_sector hc Q hZp hZG hNo
      (Or.inr hY.2.2.2.1) hyQ
    exact disjoint_left.1 hQD hr.2 (hInside (Or.inl hr.1))
  exact ⟨i,P,Q,hPX,hPY,hP,hQ,hxP,hyQ,hPD,hQD,hPC,hQC⟩

end GeneralMultibrot.ActualDLThinPetalExcursion
