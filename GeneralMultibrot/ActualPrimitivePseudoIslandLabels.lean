/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Genuine enlarged regular Galois islands indexed by the actual
transported local monodromy cosets. No sector-count or total-degree
proxy; these are the same physical components that carry the retained
vertical paths and the literal source-disk map. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoIslandDown
public import GeneralMultibrot.PrimitiveActualGaloisIslands
public import GeneralMultibrot.PrimitiveCoverIslandRank
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoIslandDown
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMonodromyDiskModel
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitiveActualGaloisIslands GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualPrimitivePseudoIslandLabels
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "O₀"=>Q.O.outer
local notation "hp₀"=>covered (τ:=τ) O₀ hd
local notation "G₀"=>globalGroup (τ:=τ) O₀ hd
variable [LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)]
variable {n:ℕ}(u:Fin (n+1)≃↥(Sheet (τ:=τ) Q.O.outer))
local notation "S₀"=>Regular u
local notation "g₀"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u
local notation "f₀"=>factor u
local notation "hc₀"=>projection_cover hp₀ u
local notation "H₀"=>localGroup (τ:=τ) O₀ hd
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)

def marked (i:ZMod p)(g:G₀):S₀:=localFrame hp₀ u (localPoint (τ:=τ) O₀ i) (localPath (τ:=τ) O₀ i) g
theorem marked_proj (i:ZMod p)(g:G₀):g₀ (marked Q u i g)=localPoint (τ:=τ) O₀ i:=
  (localFrame hp₀ u (localPoint (τ:=τ) O₀ i) (localPath (τ:=τ) O₀ i) g).property
theorem marked_small (i:ZMod p)(g:G₀):g₀ (marked Q u i g)∈small Q i:=by
  rw [marked_proj]
  exact (localPoint (τ:=τ) O₀ i).property
theorem marked_large (i:ZMod p)(g:G₀):marked Q u i g∈islandRegion Q g₀ i:=
  actual_small_large Q i (Rbig Q i) (radius_bounds Q (some (phase i))).2.1 (marked_small Q u i g)

def isl (i:ZMod p)(g:G₀):Isl Q g₀:=islAt Q g₀ i (marked Q u i g) (marked_large Q u i g)

include Ex in
/-- Equality is precisely equality of the original true local
left cosets; enlargement of the marked target collars adds no
monodromy, by the checked actual compression. -/
theorem actual_isl_eq (i:ZMod p)(g g':G₀):
    isl Q u i g=isl Q u i g'↔∃η∈H₀ i,g'.val=η*g.val:=by
  let x:=marked Q u i g
  let y:=marked Q u i g'
  have hs:g₀ x∈small Q i:=marked_small Q u i g
  have hs':g₀ y∈small Q i:=marked_small Q u i g'
  have hl:marked Q u i g∈islandRegion Q g₀ i:=marked_large Q u i g
  have hl':marked Q u i g'∈islandRegion Q g₀ i:=marked_large Q u i g'
  have hR:=radius_bounds Q (some (phase i))
  have hComp: y∈connectedComponentIn (islandRegion Q g₀ i) x ↔
      y∈connectedComponentIn (g₀ ⁻¹' small Q i) x:=by
    constructor
    · exact (actual_prepared_island_components Q i (Rbig Q i) hR.2.1 hR.2.2 Ex hc₀).1 x y hs hs'
    · intro hy
      have hSub:g₀ ⁻¹' small Q i⊆islandRegion Q g₀ i:=
        preimage_mono (actual_small_large Q i (Rbig Q i) hR.2.1)
      exact connectedComponentIn_mono x hSub hy
  have hCoset:
      connectedComponentIn (g₀ ⁻¹' small Q i) x=connectedComponentIn (g₀ ⁻¹' small Q i) y↔
        ∃η∈H₀ i,g'.val=η*g.val:=by
    exact actual_island_eq hp₀ u (localPoint (τ:=τ) O₀ i) (localPath (τ:=τ) O₀ i) (Copen (τ:=τ) O₀ i) g g'
  have hEq:isl Q u i g=isl Q u i g'↔y∈connectedComponentIn (islandRegion Q g₀ i) x:=
    islAt_eq Q g₀ hl hl'
  refine hEq.trans (hComp.trans ((?_ : y∈connectedComponentIn (g₀ ⁻¹' small Q i) x ↔
    connectedComponentIn (g₀ ⁻¹' small Q i) x=connectedComponentIn (g₀ ⁻¹' small Q i) y).trans hCoset))
  exact ⟨connectedComponentIn_eq,fun he=>by rw [he];exact mem_connectedComponentIn hs'⟩

include Ex in
/-- The actual countable/finite family of enlarged upper island
components has no extra components lacking a transported local
fiber marker. -/
theorem actual_isl_surj (J:Isl Q g₀):∃i g,isl Q u i g=J:=by
  let i:=J.1
  obtain ⟨x,hx,hs⟩:=every_island_small Q g₀ hc₀ Ex J
  let a:small Q i:=⟨g₀ x,hs⟩
  let b:small Q i:=localPoint (τ:=τ) O₀ i
  letI:PathConnectedSpace (small Q i):=(localRank (τ:=τ) O₀ i).1
  let γ:Path a b:=(PathConnectedSpace.joined a b).somePath
  let β:Path (g₀ x) b.val:=γ.map continuous_subtype_val
  let hCov:IsCoveringMap g₀:=hc₀
  have hβ0:β 0=g₀ x:=β.source
  let L:=hCov.liftPath β.toContinuousMap x hβ0
  have hL(t:unitInterval):g₀ (L t)=β t:=congrFun (hCov.liftPath_lifts β.toContinuousMap x hβ0) t
  have hL0:L 0=x:=hCov.liftPath_zero β.toContinuousMap x hβ0
  let y:=L 1
  have hy:g₀ y∈{b.val}:=(mem_singleton_iff.2 ((hL 1).trans β.target))
  let Y:g₀ ⁻¹' {b.val}:=⟨y,hy⟩
  let t:=fiberTransport hc₀ (localPath (τ:=τ) O₀ i).symm
  let g:G₀:=(baseRegEquiv hp₀ u).symm (t Y)
  have hFrame:marked Q u i g=y:=by
    change ((t.symm ((baseRegEquiv hp₀ u) ((baseRegEquiv hp₀ u).symm (t Y)))):S₀)=y
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have hRange:range L⊆islandRegion Q g₀ i:=by
    rintro z ⟨t,rfl⟩
    change g₀ (L t)∈large Q i (Rbig Q i)
    rw [hL]
    exact actual_small_large Q i (Rbig Q i) (radius_bounds Q (some (phase i))).2.1 (γ t).property
  have hxy:y∈connectedComponentIn (islandRegion Q g₀ i) x:=
    (isPreconnected_range L.continuous).subset_connectedComponentIn ⟨0,hL0⟩ hRange ⟨1,rfl⟩
  obtain ⟨z,hz,hJ⟩:=J.2.property
  have hx':x∈connectedComponentIn (islandRegion Q g₀ i) z:=by
    change x∈connectedComponentIn (islandRegion Q g₀ J.1) z
    rw [←hJ];exact hx
  have hY:y∈connectedComponentIn (islandRegion Q g₀ i) z:=by rwa [connectedComponentIn_eq hx']
  refine ⟨i,g,?_⟩
  have ht:islAt Q g₀ i z hz=J:=by
    rcases J with ⟨j,⟨V,hV⟩⟩
    change V=connectedComponentIn (islandRegion Q g₀ j) z at hJ
    cases hJ
    rfl
  rw [←ht]
  exact ((islAt_eq Q g₀ hz (marked_large Q u i g)).2 (by rw [hFrame];exact hY)).symm

include Ex in
theorem actual_islands_finite [Finite ↥G₀]:Finite (Isl Q g₀):=
  Finite.of_surjective (fun z:ZMod p×G₀=>isl Q u z.1 z.2)
    (fun I=>by obtain ⟨i,g,h⟩:=actual_isl_surj Q u Ex I;exact ⟨(i,g),h⟩)

/-- Literal factor coordinate on the transported local regular frame;
the physical disk below is exactly the original actual dk label. -/
theorem actual_down_isl (i:ZMod p)(g:G₀):
    down Q g₀ f₀ hc₀ (projection_factor u) Ex (isl Q u i g)=
       dk O₀ hd i (g.val (u 0)):=by
  let x:=marked Q u i g
  let Z:=isl Q u i g
  have hx:x∈Z.2.val:=mem_connectedComponentIn (marked_large Q u i g)
  have hs:g₀ x∈small Q i:=marked_small Q u i g
  have he:down Q g₀ f₀ hc₀ (projection_factor u) Ex Z=
      diskLabel Q i (f₀ x) (by rw [projection_factor u x];exact hs):=
    actual_down_small Q g₀ f₀ hc₀ (factor_cont u) (projection_factor u) Ex Z x hx hs
  rw [he]
  have hCoord:=coordinate_localFrame hp₀ u (localPoint (τ:=τ) O₀ i) (localPath (τ:=τ) O₀ i) g 0
  have hEq:f₀ x=(localSheet O₀ hd i (g.val (u 0))).val:=congrArg Subtype.val hCoord
  apply Subtype.ext
  change connectedComponentIn (Q.M.pre (τ*p) i) (f₀ x).val=
    connectedComponentIn (Q.M.pre (τ*p) i) (pos O₀ hd i (g.val (u 0)))
  rw [hEq]
  rfl

include Ex in
/-- The marked local fiber is identified by literal path transport,
then the verified coset equality bounds its cardinal by the actual
local cover group. -/
theorem actual_isl_local_fiber_bound (i:ZMod p)(g:G₀):
    ((isl Q u i g).2.val∩g₀ ⁻¹' {(localPoint (τ:=τ) O₀ i:X₀)}).encard≤Nat.card ↥(H₀ i):=by
  letI:Finite ↥(Sheet (τ:=τ) O₀):=Finite.of_equiv (Fin (n+1)) u
  letI:Finite ↥(H₀ i):=inferInstance
  let l:=localPoint (τ:=τ) O₀ i
  let t:=fiberTransport hc₀ (localPath (τ:=τ) O₀ i).symm
  let e:G₀≃↥(g₀ ⁻¹' {(localPoint (τ:=τ) O₀ i:X₀)}):=
    (baseRegEquiv hp₀ u).trans t.symm
  apply GeneralMultibrot.PrimitiveCoverIslandRank.component_coset_fiber_bound G₀ (H₀ i) g e
  intro g' hg'
  change marked Q u i g'∈(isl Q u i g).2.val at hg'
  have hI:isl Q u i g=isl Q u i g':=
    (islAt_eq Q g₀ (marked_large Q u i g) (marked_large Q u i g')).2 hg'
  exact (actual_isl_eq Q u Ex i g g').1 hI

include Ex in
theorem actual_large_rank (i:ZMod p):Gen τ (large Q i (Rbig Q i)):=by
  have hR:=radius_bounds Q (some (phase i))
  obtain ⟨T,h0,hInto,h1,hSmall⟩:=actual_prepared_island_clamp Q i (Rbig Q i) hR.2.1 hR.2.2 Ex
  exact GeneralMultibrot.PrimitiveCoverIslandRank.enlarged_rank
    (actual_small_large Q i (Rbig Q i) hR.2.1) T h0 hInto h1 (localRank (τ:=τ) O₀ i)

include Ex in
theorem actual_isl_fiber_bound (i:ZMod p)(g:G₀)(x:X₀):
    ((isl Q u i g).2.val∩g₀ ⁻¹' {x}).encard≤Nat.card ↥(H₀ i):=by
  let L:=large Q i (Rbig Q i)
  letI:PathConnectedSpace L:=(actual_large_rank Q Ex i).1
  have hB:(localPoint (τ:=τ) O₀ i:X₀)∈L:=
    actual_small_large Q i (Rbig Q i) (radius_bounds Q (some (phase i))).2.1 (localPoint (τ:=τ) O₀ i).property
  exact GeneralMultibrot.PrimitiveCoverIslandRank.component_fiber_bound hc₀ hB (actual_isl_local_fiber_bound Q u Ex i g) x

include Ex in
/-- Exact fundamental group size bound for one actual enlarged
physical island, with its own local group degree. -/
theorem actual_isl_rank (i:ZMod p)(g:G₀)(hGp:IsProperMap g₀)
    (hFin:∀x:X₀,(g₀ ⁻¹' {x}).Finite):Gen (Nat.card ↥(H₀ i)*τ) ((isl Q u i g).2.val):=by
  have hR:=radius_bounds Q (some (phase i))
  exact GeneralMultibrot.PrimitiveCoverIslandRank.actual_component_rank hc₀
    (actual_large_open Q i (Rbig Q i) hR.2.1 hR.2.2 Ex) hGp hFin (marked_large Q u i g)
    (actual_large_rank Q Ex i) (actual_isl_fiber_bound Q u Ex i g)

end GeneralMultibrot.ActualPrimitivePseudoIslandLabels
