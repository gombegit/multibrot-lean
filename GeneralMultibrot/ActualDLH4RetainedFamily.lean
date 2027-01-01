/-
Complete actual DL-bridge Lemma 1 family operation. The input
already has its actual unique essential marked gap per original
good leaf; the two corner families are measured in its true
periodic inverse chart, removed by measurable hulls, and the
remaining originally chosen physical gap/seed data are retained.
-/
module
public import GeneralMultibrot.ActualDLH4CornerPruning

@[expose] public section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Pure preservation of every original actual raw gap field,
adding the two genuinely verified corner inequalities. -/
def PeriodicH4RawGap.toGood {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {HS:Sys Y N P h}{HT:Sys Y' N' Q k}{a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    {C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e)}{M:MarkedFlower HT b}
    {q f:ℂ→ℂ}{D K:Set ℂ}{L:MarkedInitialLift (M.R.W-2) q f D}{x:ℝ}
    (G:PeriodicH4RawGap (HS:=HS) C M L K x)
    (hLeft:2≤M.lower (C.b (G.β.path 0).re))(hRight:M.lower (C.b (G.β.path 0).re)≤M.R.W-2):
    PeriodicH4GoodGap (HS:=HS) C M L K x:=
  ⟨G.hx,G.s,G.t,G.hs,G.st,G.ht,G.p,G.hp,G.low,G.start,G.split,G.β,G.middle,hLeft,hRight⟩

/-- Actual retained corner-good family with measurable transverse
set of measure ≥(1−2δ)K, preserving the original selected g, exact
proper middle β and earlier seed, K=W−2. -/
theorem actual_periodic_H4_retained_family {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (E:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=E.T (a.T z))(M:MarkedFlower HT b)(hW:5<M.R.W)
    {q f:ℂ→ℂ}{D K:Set ℂ}(L:MarkedInitialLift (M.R.W-2) q f D)
    (qi:InjOn q (Bx (M.R.W-2))){T:Set ℝ}(hT:T⊆Ioo 0 (M.R.W-2))(hTm:MeasurableSet T)
    (G:∀x:T,PeriodicH4RawGap (HS:=HS) C M L K (x:ℝ))
    {δ:ℝ}(hδ:0≤δ)(hδ1:δ<1)(hBudget:6≤δ*(M.R.W-2))
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume T):
    ∃T':Set ℝ,∃hSub:T'⊆T,MeasurableSet T'∧
      ENNReal.ofReal ((1-2*δ)*(M.R.W-2))≤volume T'∧
      ∃G':∀x:T',PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ),
        ∀x:T',let V:=G ⟨x,hSub x.2⟩
          (G' x).s=V.s∧(G' x).t=V.t∧(G' x).p=V.p∧(G' x).β=V.β:=by
  let A:Set ℝ:={x|∃hx:x∈T,M.lower (C.b ((G ⟨x,hx⟩).β.path 0).re)<2}
  let B:Set ℝ:={x|∃hx:x∈T,M.R.W-2<M.lower (C.b ((G ⟨x,hx⟩).β.path 0).re)}
  have hAT:A⊆T:=fun _ hx=>hx.choose
  have hBT:B⊆T:=fun _ hx=>hx.choose
  have hA:volume A≤3:=actual_periodic_H4_corner_bad_mass HS HT a b C E hSq M hW L qi hT G false A hAT
    (by intro x;simpa using x.2.choose_spec)
  have hB:volume B≤3:=actual_periodic_H4_corner_bad_mass HS HT a b C E hSq M hW L qi hT G true B hBT
    (by intro x;simpa using x.2.choose_spec)
  obtain ⟨T',hT'm,hSub,hDA,hDB,hMass'⟩:=actual_H4_measurable_corner_retention
    (show 0<M.R.W-2 by linarith) hδ hδ1 hBudget T hT hTm hMass A B hA hB
  have hLeft(x:T'):2≤M.lower (C.b ((G ⟨x,hSub x.2⟩).β.path 0).re):=by
    by_contra! hn
    exact disjoint_left.mp hDA x.2 ⟨hSub x.2,hn⟩
  have hRight(x:T'):M.lower (C.b ((G ⟨x,hSub x.2⟩).β.path 0).re)≤M.R.W-2:=by
    by_contra! hn
    exact disjoint_left.mp hDB x.2 ⟨hSub x.2,hn⟩
  let G':∀x:T',PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ):=fun x=>
    (G ⟨x,hSub x.2⟩).toGood (hLeft x) (hRight x)
  exact ⟨T',hSub,hT'm,hMass',G',fun x=>⟨rfl,rfl,rfl,rfl⟩⟩

end GeneralMultibrot.ActualDLRealAttachment
