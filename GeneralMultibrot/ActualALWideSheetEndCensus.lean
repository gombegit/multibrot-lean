/- Assemble the exact S4 endpoint counts on the actual common
trim sheet atlas. For every true physical low or far mark,
count on the SAME original selected middle vertical line
using the genuine proper covering and actual local d^s degree.
No total-return-degree estimate is used. Source only. -/
module
public import GeneralMultibrot.ActualALWideSheetMiddleLines
public import GeneralMultibrot.ActualALIncidentAuxiliaryMetric
public import GeneralMultibrot.ActualALGivenSheetEndCount
public import GeneralMultibrot.ActualALSheetApproachLabel
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualFinePeripheralSheetCensus
open GeneralMultibrot.ActualALGivenSheetEndCount
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALWideSheetMiddleLines
open GeneralMultibrot.ActualALIncidentAuxiliaryMetric
namespace GeneralMultibrot.ActualALWideSheetEndCensus
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {p m n e:ℕ}{X Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (M:∀i,FullMarkedFlower H (a i))(hSame:∀i,D.R i=(M i).M.R)
variable (Wset:Finset (Fin m))(hw:∀i:Wset,5<(M i.val).M.R.W)
variable {F:ℂ→ℂ}(Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
variable (A:WideSheetFamily (X:=X) (F:=F) (e:=e) a M Wset)
variable (Mid:∀i:Wset,MiddleLines (M i.val))
variable (K:Fin n→Set ℂ)(θ Q:Fin n→ℂ→ℂ)(k:Fin n→ℝ)
variable (UE:∀i,UniversalEnd X (𝓝ˢ (K i)) (θ i) (Q i) (k i))
variable (phase:Fin n→Fin p)
variable (C:∀i,MarkedCoverIso (Q i) (P (some (phase i))) F (k i) (h (some (phase i))))
local notation "Atlas"=>physicalSheetAtlas a D M hSame Wset hw A
local notation "J"=>Wset×Fin e

def lc(i:Wset):∀j,ContinuousOn (A.Q i j) (trim M Wset i)∧MapsTo (A.Q i j) (trim M Wset i) X∧
    ∀z∈trim M Wset i,F (A.Q i j z)=ActualALWideSheetAtlas.k a M Wset i z:=
  fun j=>⟨(A.trimLift i j).1.continuousOn,(A.trimLift i j).2.1,(A.trimLift i j).2.2.2⟩

/-- One physical endpoint label for each selected trim sheet.
The approach is not a combinatorial label assumption; it is
the genuine complete compact-end filter of that very sheet
on the actual middle line. ActualSheetApproachLabel constructs
these labels from the complete physical inverse union. -/
structure SheetEndLabels where
  lo:J→Fin n
  hi:J→Fin n
  lowPhase:∀j,(a j.1.val).e=some (phase (lo j))
  highPhase:∀j,(a j.1.val).f=some (phase (hi j))
  lowerApproach:∀j,approaches (K:=K (lo j)) (chosenVertical (A.Q j.1) (lc a M Wset A j.1) (Mid j.1).v₀ j.2)
  upperApproach:∀j,approaches (K:=K (hi j)) (chosenVertical (A.Q j.1) (lc a M Wset A j.1) (Mid j.1).v₁ j.2)

variable (E:SheetEndLabels a M Wset A Mid K phase)

include UE Fm Fc

theorem actual_low_end_sheet_budget {dmax:ℕ}(hD:∀i,(C i).e.toNat≤dmax)
    (i:Fin n)(j:Wset)(he:(a j.val).e=some (phase i)):
    {l:Fin e|approaches (K:=K i) (chosenVertical (A.Q j) (lc a M Wset A j) (Mid j).v₀ l)}.ncard≤dmax:=by
  let α:ProperIdealPath (h (some (phase i))) 0 (h (some (phase i))) univ univ:=
    ⟨(Mid j).α.path,by simpa only[←he] using (Mid j).α.interior,
      ⟨mem_univ _,(Mid j).α.start.2⟩,⟨mem_univ _,by simpa only[←he] using (Mid j).α.finish.2⟩⟩
  have hV:∀t:ActualFinePeripheralSheetCensus.J,ActualALWideSheetAtlas.k a M Wset j ((Mid j).v₀ t)=P (some (phase i)) (α.path t.1):=by
    intro t
    exact ((Mid j).near t).trans (congrArg (fun e=>P e ((Mid j).α.path t.1)) he)
  have hInject:InjOn (ActualALWideSheetAtlas.k a M Wset j) (trim M Wset j):=by
    intro x hx y hy heq
    let W:ℝ:=(M j.val).M.R.W
    have hSub:trim M Wset j⊆GeneralMultibrot.FoliatedRectangleFlow.Bx W:=fun z hz=>⟨⟨by linarith[hz.1.1],by linarith[hz.1.2]⟩,hz.2⟩
    exact meet_self H (M j.val).M.R (hSub hx) (hSub hy) hx.1 hy.1 heq
  exact actual_given_sheet_local_end_budget (UE i) (H.af (some (phase i))) (C i) Fm Fc
    (A.Q j) (lc a M Wset A j) (A.disj j) (A.full j) hInject α (Mid j).v₀ (Mid j).c₀ hV (hD i)

theorem actual_high_end_sheet_budget {dmax:ℕ}(hD:∀i,(C i).e.toNat≤dmax)
    (i:Fin n)(j:Wset)(he:(a j.val).f=some (phase i)):
    {l:Fin e|approaches (K:=K i) (chosenVertical (A.Q j) (lc a M Wset A j) (Mid j).v₁ l)}.ncard≤dmax:=by
  let α:ProperIdealPath (h (some (phase i))) 0 (h (some (phase i))) univ univ:=
    ⟨(Mid j).β.path,by simpa only[←he] using (Mid j).β.interior,
      ⟨mem_univ _,(Mid j).β.start.2⟩,⟨mem_univ _,by simpa only[←he] using (Mid j).β.finish.2⟩⟩
  have hV:∀t:ActualFinePeripheralSheetCensus.J,ActualALWideSheetAtlas.k a M Wset j ((Mid j).v₁ t)=P (some (phase i)) (α.path t.1):=by
    intro t
    exact ((Mid j).far t).trans (congrArg (fun e=>P e ((Mid j).β.path t.1)) he)
  have hInject:InjOn (ActualALWideSheetAtlas.k a M Wset j) (trim M Wset j):=by
    intro x hx y hy heq
    let W:ℝ:=(M j.val).M.R.W
    have hSub:trim M Wset j⊆GeneralMultibrot.FoliatedRectangleFlow.Bx W:=fun z hz=>⟨⟨by linarith[hz.1.1],by linarith[hz.1.2]⟩,hz.2⟩
    exact meet_self H (M j.val).M.R (hSub hx) (hSub hy) hx.1 hy.1 heq
  exact actual_given_sheet_local_end_budget (UE i) (H.af (some (phase i))) (C i) Fm Fc
    (A.Q j) (lc a M Wset A j) (A.disj j) (A.full j) hInject α (Mid j).v₁ (Mid j).c₁ hV (hD i)

/-- The finite filtering operation below counts the actual same
sheet indices approaching the indicated physical compact hole.
The projection onto each rectangle's sheet number is injective
on this filter. The true endpoint counts supply the local d^s
bound for the auxiliary metric. -/
theorem actual_endpoint_census_of_marked_approaches {dmax:ℕ}
    (hD:∀i,(C i).e.toNat≤dmax):
    ActualEndpointCensus a D Atlas E.lo E.hi phase dmax:=by
  classical
  refine ⟨E.lowPhase,E.highPhase,?_,?_⟩
  · intro i j
    let S:=Finset.univ.filter fun r:J=>E.lo r=i∧(Atlas).label r=j
    change S.card≤dmax
    by_cases hS:S.Nonempty
    · obtain ⟨r,hr⟩:=hS
      have hR:(E.lo r=i∧r.1.val=j):=(Finset.mem_filter.1 hr).2
      let j':Wset:=⟨j,hR.2 ▸ r.1.2⟩
      have he:(a j'.val).e=some (phase i):=by
        have hh:=E.lowPhase r
        rw[hR.1,hR.2] at hh
        exact hh
      let U:=Finset.univ.filter fun l:Fin e=>approaches (K:=K i)
        (chosenVertical (A.Q j') (lc a M Wset A j') (Mid j').v₀ l)
      have hU:U.card≤dmax:=by
        rw[←Set.ncard_coe_finset]
        have hh:(↑U:Set (Fin e))={l:Fin e|approaches (K:=K i)
          (chosenVertical (A.Q j') (lc a M Wset A j') (Mid j').v₀ l)}:=by ext l;simp[U]
        rw[hh]
        exact actual_low_end_sheet_budget a M Wset Fm Fc A Mid K θ Q k UE phase C hD i j' he
      have hMap:Set.MapsTo (Prod.snd:J→Fin e) S U:=by
        intro r hr
        have hR':E.lo r=i∧r.1.val=j:=(Finset.mem_filter.1 hr).2
        have hj:r.1=j':=Subtype.ext hR'.2
        apply Finset.mem_filter.2
        refine ⟨Finset.mem_univ _,?_⟩
        have hh:=E.lowerApproach r
        rw[hR'.1] at hh
        exact hj ▸ hh
      have hI:Set.InjOn (Prod.snd:J→Fin e) S:=by
        intro r hr u hu h
        have hr':r.1.val=j:=(Finset.mem_filter.1 hr).2.2
        have hu':u.1.val=j:=(Finset.mem_filter.1 hu).2.2
        exact Prod.ext (Subtype.ext (hr'.trans hu'.symm)) h
      exact (Finset.card_le_card_of_injOn Prod.snd hMap hI).trans hU
    · rw[Finset.not_nonempty_iff_eq_empty.1 hS,Finset.card_empty];exact Nat.zero_le _
  · intro i j
    let S:=Finset.univ.filter fun r:J=>E.hi r=i∧(Atlas).label r=j
    change S.card≤dmax
    by_cases hS:S.Nonempty
    · obtain ⟨r,hr⟩:=hS
      have hR:(E.hi r=i∧r.1.val=j):=(Finset.mem_filter.1 hr).2
      let j':Wset:=⟨j,hR.2 ▸ r.1.2⟩
      have he:(a j'.val).f=some (phase i):=by
        have hh:=E.highPhase r
        rw[hR.1,hR.2] at hh
        exact hh
      let U:=Finset.univ.filter fun l:Fin e=>approaches (K:=K i)
        (chosenVertical (A.Q j') (lc a M Wset A j') (Mid j').v₁ l)
      have hU:U.card≤dmax:=by
        rw[←Set.ncard_coe_finset]
        have hh:(↑U:Set (Fin e))={l:Fin e|approaches (K:=K i)
          (chosenVertical (A.Q j') (lc a M Wset A j') (Mid j').v₁ l)}:=by ext l;simp[U]
        rw[hh]
        exact actual_high_end_sheet_budget a M Wset Fm Fc A Mid K θ Q k UE phase C hD i j' he
      have hMap:Set.MapsTo (Prod.snd:J→Fin e) S U:=by
        intro r hr
        have hR':E.hi r=i∧r.1.val=j:=(Finset.mem_filter.1 hr).2
        have hj:r.1=j':=Subtype.ext hR'.2
        apply Finset.mem_filter.2
        refine ⟨Finset.mem_univ _,?_⟩
        have hh:=E.upperApproach r
        rw[hR'.1] at hh
        exact hj ▸ hh
      have hI:Set.InjOn (Prod.snd:J→Fin e) S:=by
        intro r hr u hu h
        have hr':r.1.val=j:=(Finset.mem_filter.1 hr).2.2
        have hu':u.1.val=j:=(Finset.mem_filter.1 hu).2.2
        exact Prod.ext (Subtype.ext (hr'.trans hu'.symm)) h
      exact (Finset.card_le_card_of_injOn Prod.snd hMap hI).trans hU
    · rw[Finset.not_nonempty_iff_eq_empty.1 hS,Finset.card_empty];exact Nat.zero_le _

end GeneralMultibrot.ActualALWideSheetEndCensus
