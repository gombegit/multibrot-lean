/- Genuine finite corrected regular frame islands over actual
punctured fine physical phase marks. Label/coset/down calibration is
independent of later enlargement; that enlargement must preserve
these very components by an actual physical collar homotopy. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFrameDeck
public import GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.ActualPrimitivePseudoMonodromyDiskModel
open GeneralMultibrot.ActualPrimitivePseudoDiskFibers
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisIslands
namespace GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O
local notation "π₀"=>π (τ:=τ) O
local notation "baseX"=>commonPoint (τ:=τ) O
local notation "hp₀"=>covered (τ:=τ) O hd
local notation "G₀"=>globalGroup (τ:=τ) O hd
local notation "H₀"=>localGroup (τ:=τ) O hd
variable {m:ℕ}(u:Fin (m+1)≃↥(Sheet (τ:=τ) O))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=m) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=m) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=m) u
variable [lpc:LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O)]
local notation "small"=>C (τ:=τ) O
def region (i:ZMod p):Set S₀:=g₀⁻¹' small i

def Isl:=Σ i:ZMod p,{V:Set S₀|∃z∈region O u i,V=connectedComponentIn (region O u i) z}

def atPoint (i:ZMod p)(z:S₀)(hz:z∈region O u i):Isl O u:=
  ⟨i,⟨connectedComponentIn (region O u i) z,⟨z,hz,rfl⟩⟩⟩

theorem atPoint_eq (i:ZMod p){z w:S₀}(hz:z∈region O u i)(hw:w∈region O u i):
    atPoint O u i z hz=atPoint O u i w hw↔w∈connectedComponentIn (region O u i) z:=by
  constructor
  · intro h
    have he:=congrArg (fun I:Isl O u=>I.2.val) h
    change connectedComponentIn (region O u i) z=connectedComponentIn (region O u i) w at he
    rw[he];exact mem_connectedComponentIn hw
  · intro h
    have hEq:(atPoint O u i z hz).2=(atPoint O u i w hw).2:=Subtype.ext (connectedComponentIn_eq h)
    exact congrArg (fun a=> (⟨i,a⟩:Isl O u)) hEq

def marked (i:ZMod p)(g:G₀):S₀:=localFrame (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u (localPoint (τ:=τ) O i) (localPath (τ:=τ) O i) g

theorem marked_mem (i:ZMod p)(g:G₀):marked O hd u i g∈region O u i:=by
  change g₀ (marked O hd u i g)∈small i
  unfold marked
  rw[(localFrame (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u (localPoint (τ:=τ) O i) (localPath (τ:=τ) O i) g).property]
  exact (localPoint (τ:=τ) O i).property

def isl (i:ZMod p)(g:G₀):Isl O u:=atPoint O u i (marked O hd u i g) (marked_mem O hd u i g)

theorem actual_fine_isl_eq (i:ZMod p)(g g':G₀):
    isl O hd u i g=isl O hd u i g'↔∃η∈H₀ i,g'.val=η*g.val:=by
  have h:=actual_island_eq (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u (localPoint (τ:=τ) O i) (localPath (τ:=τ) O i) (Copen (τ:=τ) O i) g g'
  constructor
  · intro he
    exact h.1 (congrArg (fun I:Isl O u=>I.2.val) he)
  · intro he
    have hEq:(isl O hd u i g).2=(isl O hd u i g').2:=Subtype.ext (h.2 he)
    exact congrArg (fun a=>(⟨i,a⟩:Isl O u)) hEq

theorem actual_fine_isl_surj (J:Isl O u):∃i g,isl O hd u i g=J:=by
  obtain ⟨i,⟨V,z,hz,hV⟩⟩:=J
  let a:small i:=⟨g₀ z,hz⟩
  let b:small i:=localPoint (τ:=τ) O i
  letI:PathConnectedSpace (small i):=(localRank (τ:=τ) O i).1
  let γ:Path a b:=PathConnectedSpace.somePath a b
  let β:Path (g₀ z) b.val:=γ.map continuous_subtype_val
  let hc:=projection_cover (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u
  let L:=hc.liftPath β.toContinuousMap z β.source
  have hL(t:unitInterval):g₀ (L t)=β t:=congrFun (hc.liftPath_lifts β.toContinuousMap z β.source) t
  have hL0:L 0=z:=hc.liftPath_zero β.toContinuousMap z β.source
  let y:=L 1
  have hy:g₀ y=b.val:=(hL 1).trans β.target
  let Y:g₀⁻¹'{b.val}:=⟨y,hy⟩
  let t:=fiberTransport hc (localPath (τ:=τ) O i).symm
  let g:G₀:=(baseRegEquiv (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u).symm (t Y)
  have hFrame:marked O hd u i g=y:=by
    change ((t.symm ((baseRegEquiv (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u) ((baseRegEquiv (P:=π₀) (x₀:=baseX) (m:=m) hp₀ u).symm (t Y)))):S₀)=y
    rw[Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  have hR:range L⊆region O u i:=by
    rintro w ⟨s,rfl⟩
    change g₀ (L s)∈small i
    rw[hL]
    exact (γ s).property
  have hzy:y∈connectedComponentIn (region O u i) z:=
    (isPreconnected_range L.continuous).subset_connectedComponentIn ⟨0,hL0⟩ hR ⟨1,rfl⟩
  refine ⟨i,g,?_⟩
  have hEq:isl O hd u i g=atPoint O u i z hz:=
    ((atPoint_eq O u i hz (marked_mem O hd u i g)).2 (by rw[hFrame];exact hzy)).symm
  rw[hEq]
  exact congrArg (fun a=>(⟨i,a⟩:Isl O u)) (Subtype.ext hV.symm)

include hd lpc in
theorem actual_fine_islands_finite:Finite (Isl O u):=by
  letI:Finite ↥(Sheet (τ:=τ) O):=Finite.of_equiv (Fin (m+1)) u
  letI:Finite G₀:=inferInstance
  exact Finite.of_surjective (fun q:ZMod p×G₀=>isl O hd u q.1 q.2)
    (fun J=>by obtain ⟨i,g,h⟩:=actual_fine_isl_surj O hd u J;exact ⟨(i,g),h⟩)

end GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
