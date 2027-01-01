/- Recovery reconstruction: exact upper sewn Galois frame labels,
actual local coset correspondence, and lower disk projection. -/
module
public import GeneralMultibrot.ActualALSewnUpperRim
public import GeneralMultibrot.ActualALSewnUpperDeckIslands
public import GeneralMultibrot.PrimitiveActualGaloisIslands
public import GeneralMultibrot.ActualPrimitiveNestedIslandCover
public import GeneralMultibrot.PrimitiveCoverIslandRank
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnEnlargedIslandRank GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.ActualALSewnUpperDeckIslands
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitiveActualGaloisIslands GeneralMultibrot.PrimitiveActualLocalMonodromy
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PrimitiveCoverIslandRank
open GeneralMultibrot.ActualPrimitiveNestedIslandCover GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnUpperFrameLabels
set_option maxHeartbeats 3300000
set_option autoImplicit false
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
local notation "Mon"=>monodromyGroup D.cover w
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u

def marked (_Q:UpperCollars D w M) (u:Fin (n+1)≃Sheet w) (i:ZMod p)(g:Mon):Regular u:=localFrame D.cover u (M.x i) (M.γ i) g

theorem marked_proj(i:ZMod p)(g:Mon):π (marked Q u i g)=(M.x i:target R):=
  (localFrame D.cover u (M.x i) (M.γ i) g).property

theorem marked_small(i:ZMod p)(g:Mon):π (marked Q u i g)∈small D w M i:=by
  rw[marked_proj]
  exact (M.x i).property

theorem marked_large(i:ZMod p)(g:Mon):marked Q u i g∈islandRegion Q π i:=
  Q.smallSub i (marked_small Q u i g)

def isl(i:ZMod p)(g:Mon):Isl Q π:=islAt Q π i (marked Q u i g) (marked_large Q u i g)

theorem actual_nested_upper_component_reflect (i:ZMod p){x y:Regular u}
    (hx:π x∈small D w M i)(hy:π y∈small D w M i)
    (hxy:y∈connectedComponentIn (islandRegion Q π i) x):
    y∈connectedComponentIn (π⁻¹'small D w M i) x:=by
  obtain ⟨T,h0,hInto,h1,hPres⟩:=Q.clamp i
  exact actual_nested_component_reflect (projection_cover D.cover u) (Q.smallSub i)
    (Q.largeOpen i) T h0 h1 hPres hx hy hxy

/-- True enlarged islands coincide iff the original actual local
monodromy left coset agrees. -/
theorem isl_eq(i:ZMod p)(g g':Mon):
    isl Q u i g=isl Q u i g'↔∃η∈commonLocal D.cover (M.x i) (M.γ i),g'.val=η*g.val:=by
  let x:=marked Q u i g
  let y:=marked Q u i g'
  have hl:=marked_large Q u i g
  have hl':=marked_large Q u i g'
  have hComp:y∈connectedComponentIn (islandRegion Q π i) x↔y∈connectedComponentIn (π⁻¹'small D w M i) x:=by
    constructor
    · exact actual_nested_upper_component_reflect Q u i (marked_small Q u i g) (marked_small Q u i g')
    · intro hy
      exact connectedComponentIn_mono x (show π ⁻¹' small D w M i ⊆ π ⁻¹' Q.large i from preimage_mono (Q.smallSub i)) hy
  have hCoset:=actual_island_eq D.cover u (M.x i) (M.γ i) (actual_localRegion_open D w M i) g g'
  rw[show isl Q u i g=isl Q u i g'↔y∈connectedComponentIn (islandRegion Q π i) x from islAt_eq Q π i hl hl',hComp,←hCoset]
  change y∈connectedComponentIn (π⁻¹'small D w M i) x↔
    connectedComponentIn (π⁻¹'small D w M i) x=connectedComponentIn (π⁻¹'small D w M i) y
  exact ⟨connectedComponentIn_eq,fun he=>he.symm ▸ mem_connectedComponentIn (marked_small Q u i g')⟩

theorem isl_surj_at (J:Isl Q π):∃g:Mon,isl Q u J.1 g=J:=by
  obtain ⟨z,hz,he⟩:=actual_island_marked_fiber Q π (projection_cover D.cover u) J
  let Z:π⁻¹'{(M.x J.1:target R)}:=⟨z,he⟩
  let T:=fiberTransport (projection_cover D.cover u) (M.γ J.1).symm
  let g:Mon:=(baseRegEquiv D.cover u).symm (T Z)
  have hM:marked Q u J.1 g=z:=by
    change ((T.symm ((baseRegEquiv D.cover u) ((baseRegEquiv D.cover u).symm (T Z)))):Regular u)=z
    rw[Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  refine ⟨g,actual_component_mark_unique Q π _ _ (mem_connectedComponentIn (marked_large Q u J.1 g)) ?_⟩
  rw[hM];exact hz

theorem isl_surj (J:Isl Q π):∃i g,isl Q u i g=J:=by
  obtain ⟨g,hg⟩:=isl_surj_at Q u J
  exact ⟨J.1,g,hg⟩

def down(J:Isl Q π):Disk D w M:=dk D w M J.1 ((Classical.choose (isl_surj_at Q u J)).val (u 0))

theorem down_over(J:Isl Q π):ov D w M (down Q u J)=J.1:=rfl

theorem down_isl(i:ZMod p)(g:Mon):down Q u (isl Q u i g)=dk D w M i (g.val (u 0)):=by
  let J:=isl Q u i g
  let g':Mon:=Classical.choose (isl_surj_at Q u J)
  have hg':isl Q u i g'=isl Q u i g:=Classical.choose_spec (isl_surj_at Q u J)
  obtain ⟨η,hη,hEq⟩:=(isl_eq Q u i g' g).1 hg'
  change dk D w M i (g'.val (u 0))=dk D w M i (g.val (u 0))
  apply (dk_eq D w M i _ _).2
  exact MulAction.mem_orbit_iff.2 ⟨⟨η,hη⟩,by change η (g'.val (u 0))=g.val (u 0);rw[hEq];rfl⟩

/-- The real factor zero is precisely the transported lower sheet,
as an actual regular point. -/
theorem actual_factor_marked_sheet(i:ZMod p)(g:Mon):
    factor u (marked Q u i g)=sheetAt D w M i (g.val (u 0)):=by
  exact congrArg Subtype.val (coordinate_localFrame D.cover u (M.x i) (M.γ i) g 0)

theorem actual_local_frame_deck(i:ZMod p)(σ g:Mon):
    deck D.cover u σ (marked Q u i g)=marked Q u i (g*σ⁻¹):=by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change (marked Q u i g).val.val (reorder D.cover u σ j)=
    (marked Q u i (g*σ⁻¹)).val.val j
  have h1:=congrArg Subtype.val (coordinate_localFrame D.cover u (M.x i) (M.γ i) g (reorder D.cover u σ j))
  have h2:=congrArg Subtype.val (coordinate_localFrame D.cover u (M.x i) (M.γ i) (g*σ⁻¹) j)
  rw[reorder_apply D.cover u σ j] at h1
  exact h1.trans h2.symm

def islandAction:MulAction Mon (Isl Q π) where
  smul σ J:=deckIsland Q π (deck D.cover u σ) (deck_projection D.cover u σ) J
  one_smul:=by
    intro J
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    change deck D.cover u 1 '' J.2.val=J.2.val
    simp [deck_one]
  mul_smul:=by
    intro σ η J
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    change deck D.cover u (σ*η) '' J.2.val=deck D.cover u σ '' (deck D.cover u η '' J.2.val)
    rw[image_image]
    exact congrArg (fun f:Regular u→Regular u=>f '' J.2.val) (funext (deck_mul D.cover u σ η))

theorem actual_smul_isl(i:ZMod p)(σ g:Mon):
    letI:=islandAction Q u
    σ • isl Q u i g=isl Q u i (g*σ⁻¹):=by
  letI:=islandAction Q u
  have hM:=actual_local_frame_deck Q u i σ g
  apply actual_component_mark_unique Q π _ _ (z:=marked Q u i (g*σ⁻¹))
  · rw[←hM]
    exact mem_image_of_mem _ (mem_connectedComponentIn (marked_large Q u i g))
  · exact mem_connectedComponentIn (marked_large Q u i (g*σ⁻¹))

/-- The actual local frame degree has the exact true local group
order bound at every physical target point. -/
theorem actual_isl_local_fiber_bound(i:ZMod p)(g:Mon):
    ((isl Q u i g).2.val∩π⁻¹'{(M.x i:target R)}).encard≤
      Nat.card (commonLocal D.cover (M.x i) (M.γ i)):=by
  letI:Finite (Sheet w):=(D.fiberFinite w).to_subtype
  letI:Finite (commonLocal D.cover (M.x i) (M.γ i)):=inferInstance
  let T:=fiberTransport (projection_cover D.cover u) (M.γ i).symm
  let E:Mon≃↥(π⁻¹'{(M.x i:target R)}):=(baseRegEquiv D.cover u).trans T.symm
  apply GeneralMultibrot.PrimitiveCoverIslandRank.component_coset_fiber_bound Mon
    (commonLocal D.cover (M.x i) (M.γ i)) g E
  intro g' hg'
  have hM:(E g').val=marked Q u i g':=rfl
  rw[hM] at hg'
  have hI:isl Q u i g=isl Q u i g':=(islAt_eq Q π i (marked_large Q u i g) (marked_large Q u i g')).2 hg'
  exact (isl_eq Q u i g g').1 hI

theorem actual_isl_fiber_bound(i:ZMod p)(g:Mon)(x:target R):
    ((isl Q u i g).2.val∩π⁻¹'{x}).encard≤Nat.card (commonLocal D.cover (M.x i) (M.γ i)):=by
  letI:PathConnectedSpace (Q.large i):=(Q.largeRank i).1
  exact GeneralMultibrot.PrimitiveCoverIslandRank.component_fiber_bound (x:=marked Q u i g) (projection_cover D.cover u)
    (Q.smallSub i (M.x i).property) (actual_isl_local_fiber_bound Q u i g) x

end GeneralMultibrot.ActualALSewnUpperFrameLabels
