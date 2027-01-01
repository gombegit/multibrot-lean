/- Actual corrected finite raw gap physical endpoint projections. -/
module
public import GeneralMultibrot.ActualPrimitiveGapProjectionChain
public import GeneralMultibrot.ActualPrimitivePseudoSourceContours
public import GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveTrimmedGapTails
open GeneralMultibrot.ActualPrimitiveCompletedGapEnds GeneralMultibrot.ActualPrimitivePseudoSourceContours
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoCompletedGapEnds
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(hd:2≤d)
variable {U:Set ℂ}{q:ℕ}(e:Fin q≃M.level (τ*p))
local notation "n"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[n]
variable {P:Option (Fin p)→ℂ→ℂ}(r:Option (Fin p)→ℝ)
variable (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*Complex.I)) '' Icc 0 1)

include hd hFr in
/-- Both literal completed physical endpoints give their correct
target AtEnd witnesses. The terminal outer case is exactly the
outer physical complement, not an inserted phase. -/
theorem actual_pseudo_raw_gap_end_witness {g:ℝ→ℂ}{s t:ℝ}{j:Fin q}{k:Option (Fin q)}
    (G:RawGap (U:=F₀ ⁻¹' U) (K:=fun i:Fin q=>closure (e i).val) g s t (some j) k):
    AtEnd (U:=U) (P:=P) r (F₀ (G.γ 0)) (some (phase (ov (e j))))∧
      AtEnd (U:=U) (P:=P) r (F₀ (G.γ 1)) (k.map (fun i=>phase (ov (e i)))):=by
  have hOpen(i:Fin q):IsOpen (e i).val:=by
    obtain ⟨l,x,hx,hY⟩:=(e i).property
    rw [hY];exact (M.pre_open hd n l).connectedComponentIn
  have hInt(i:Fin q)(u:J):G.γ (toClosed u)∉(e i).val:=by
    have hU:=G.inner (toClosed u) (fun he=>u.property.1.ne' (congrArg Subtype.val he))
      (fun he=>u.property.2.ne (congrArg Subtype.val he))
    exact fun hz=>hU.2 (mem_iUnion.2 ⟨i,subset_closure hz⟩)
  have h0: G.γ 0∈frontier (e j).val:=actual_completed_start_frontier (hOpen j) G.γ G.start (hInt j)
  have hT0:=actual_pseudo_level_frontier_image hd (e j) _ h0
  rw [hFr] at hT0
  obtain ⟨u,hu,hU⟩:=hT0
  refine ⟨⟨(u:ℂ)+(r (some (phase (ov (e j)))):ℂ)*Complex.I,by simp,hU⟩,?_⟩
  cases k with
  |none=>
    exact G.finish
  |some k=>
    have h1:G.γ 1∈frontier (e k).val:=actual_completed_finish_frontier (hOpen k) G.γ G.finish (hInt k)
    have hT1:=actual_pseudo_level_frontier_image hd (e k) _ h1
    rw [hFr] at hT1
    obtain ⟨v,hv,hV⟩:=hT1
    exact ⟨(v:ℂ)+(r (some (phase (ov (e k)))):ℂ)*Complex.I,by simp,hV⟩

end GeneralMultibrot.ActualPrimitivePseudoCompletedGapEnds
