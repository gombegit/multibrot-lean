/- Recovery reconstruction: physical collar enlargement and genuine
clamp preserving true regularity, in a sewn return rather than a
global polynomial. All geometry is supplied by the fixed AF charts. -/
module
public import GeneralMultibrot.ActualALSewnEnlargedIslandRank
public import GeneralMultibrot.ActualPrimitivePreparedIslandClamp
public import GeneralMultibrot.PrimitiveCoverIslandRank
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnEnlargedIslandRank GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
namespace GeneralMultibrot.ActualALEnlargedCollarClamp
set_option maxHeartbeats 3000000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)
variable {Q:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles B.D Q)(H:Sys (physicalDomain B.D Q) (physicalF B.D Q) P h)
variable (L:LowSystem H)(a:Option (Fin p)→ℝ)

def Rbig (i:ZMod p):ℝ:=(a (some (phase i))+L.k (some (phase i)))/2
def sewnLarge (i:ZMod p):Set (target R):=Subtype.val ⁻¹'fill (K:=Q) (P:=P) (phase i) (Rbig H L a i)

/-- A genuine closed contour mark lies in every strictly larger
filled strip, without changing its core or its boundary parameter. -/
theorem actual_closed_contour_subset_fill {V:Set ℂ}{i:Fin p}{r R₀:ℝ}
    (hr:0<r)(hrR:r<R₀)
    (hV:V=Q i∪P (some i) '' S r)
    (hFr:frontier V=(fun x:ℝ=>P (some i) ((x:ℂ)+(r:ℂ)*Complex.I)) '' Icc 0 1):
    closure V⊆fill (K:=Q) (P:=P) i R₀:=by
  intro z hz
  rw[closure_eq_self_union_frontier] at hz
  rcases hz with hz|hz
  · rw[hV] at hz
    exact union_subset_union subset_rfl (image_mono (S_mono hrR.le)) hz
  · rw[hFr] at hz
    obtain ⟨x,hx,he⟩:=hz
    exact Or.inr ⟨(x:ℂ)+(r:ℂ)*Complex.I,by simp[S,hr,hrR],he⟩

include C in
/-- Exact actual enlarged regular collar clamp. -/
theorem actual_sewn_enlarged_clamp
    (Ex:EndExhaustion (U:=B.D) (K:=Q) P h)
    (hA:∀i:ZMod p,0<a (some (phase i))∧a (some (phase i))<L.k (some (phase i)))
    (hV:∀i,M.V i=Q (phase i)∪P (some (phase i)) '' S (a (some (phase i))))
    (hPunc:punctures R⊆⋃j,Q j)(i:ZMod p):
    let big:=Rbig H L a i
    let large:=sewnLarge (R:=R) H L a i
    (small D w M i⊆large) ∧
    ∃T:C(unitInterval×large,↥(target R)),
      (∀x:large,T (0,x)=x.val)∧(∀s x,T (s,x)∈large)∧
      (∀x,T (1,x)∈small D w M i)∧
      ∀s (x:large),x.val∈small D w M i→T (s,x)∈small D w M i:=by
  let j:=phase i
  let r:=a (some j)
  let R₀:=Rbig H L a i
  let large:=sewnLarge (R:=R) H L a i
  have hr:0<r:=(hA i).1
  have hrR:r<R₀:=by dsimp[R₀,Rbig,r,j];linarith[(hA i).2]
  have hR:R₀<L.k (some j):=by dsimp[R₀,Rbig,j];linarith[(hA i).2]
  have hh:R₀≤h (some j):=(hR.le.trans (L.half _)).trans (half_le_self (H.pos _).le)
  refine ⟨?_,?_⟩
  · intro x hx
    change x.val∈M.V i at hx
    rw[hV i] at hx
    exact union_subset_union subset_rfl (image_mono (S_mono hrR.le)) hx
  · let B₀:=fill (K:=Q) (P:=P) j R₀
    let E:large→B₀:=fun x=>⟨x.val.val,x.property⟩
    have hE:Continuous E:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    let f:I×large→ℂ:=fun q=>clamp (K:=Q) (P:=P) j r R₀ q.1 (E q.2)
    have hf:Continuous f:=(actual_clamp_continuous H L j r R₀ hr hrR hR Ex).comp (continuous_fst.prodMk (hE.comp continuous_snd))
    have hMap(q:I×large):f q∈B₀:=clamp_maps H L j r R₀ hr hR q.1 (E q.2)
    have hAvoid(q:I×large):f q∉punctures R:=actual_clamp_avoids H L j r R₀ hr hR hPunc q.1 (E q.2) q.2.val.property.2
    let T:C(I×large,↥(target R)):=⟨fun q=>⟨f q,fill_subset_outer C H j hh (hMap q),hAvoid q⟩,hf.subtype_mk _⟩
    refine ⟨T,fun x=>Subtype.ext (clamp_zero H L j r R₀ hr hR (E x)),fun s x=>hMap (s,x),?_,?_⟩
    · intro x
      change f (1,x)∈M.V i
      rw[hV i]
      exact clamp_final H L j r R₀ hr hrR hR (E x)
    · intro s x hx
      change f (s,x)∈M.V i
      rw[hV i]
      change x.val.val∈M.V i at hx
      rw[hV i] at hx
      exact clamp_small H L j r R₀ hr hrR hR s (E x) hx

end GeneralMultibrot.ActualALEnlargedCollarClamp
