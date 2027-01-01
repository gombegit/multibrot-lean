/-
A sharper actual remaining-class reduction. Local connectivity
failure gives a *pair of distinct genuine repelling infinite-orbit
parameters* that are indistinguishable by every closed physical cut
meeting the Multibrot set only finitely. Thus pairwise separation among
this class is sufficient; it is not necessary to prove every entire
rational fiber consists of repelling parameters.
-/
module
public import GeneralMultibrot.ActualIrrationalNeutralMLC
public import GeneralMultibrot.ActualRationalFibers

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ContinuumBadSet
open GeneralMultibrot.ActualParameterCensus GeneralMultibrot.ActualIrrationalNeutralMLC
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualRationalFibers
namespace GeneralMultibrot.ActualRepellingPairFiniteCutReduction
set_option maxHeartbeats 2500000

/-- Actual finite-cut equivalence of two parameter points. Cut is
allowed to be any closed subset of the physical plane with finite
intersection with M, not only parameter ray pairs. -/
def Indistinguishable (d:ℕ) (a b:ℂ):Prop:=
  ∀ L:Set ℂ,IsClosed L→(multibrotSet d∩L).Finite→
    a∉L→b∉L→b∈connectedComponentIn Lᶜ a

theorem indistinguishable_symm {d:ℕ}{a b:ℂ}
    (h:Indistinguishable d a b):Indistinguishable d b a:=by
  intro L hL hF hb ha
  have he:=h L hL hF ha hb
  rw [←connectedComponentIn_eq he]
  -- The connected component of b equals that of a.
  exact mem_connectedComponentIn ha

/-- Every nontrivial connected planar set is uncountable: its
distance projection contains a nondegenerate interval. -/
theorem nontrivial_preconnected_not_countable {L:Set ℂ}
    (hL:IsPreconnected L) (hN:L.Nontrivial):¬L.Countable:=by
  intro hCount
  obtain ⟨a,ha,b,hb,hne⟩:=hN
  let ε:=dist b a
  have hε:0<ε:=dist_pos.2 hne.symm
  have hSub:Ioo 0 ε⊆(fun z:ℂ=>dist z a) '' L:=by
    intro ρ hρ
    obtain ⟨z,hz,he⟩:=cross hL ha hb (p:=a) (by rw [dist_self];exact hρ.1.le) hρ.2.le
    exact ⟨z,hz,he⟩
  exact (Cardinal.Real.Ioo_countable_iff.1 ((hCount.image _).mono hSub)).not_gt hε

/-- Removing a countable subset of a nontrivial connected planar set
leaves at least two points; it is not assumed still connected. -/
theorem nontrivial_diff_countable {L E:Set ℂ}
    (hL:IsPreconnected L) (hN:L.Nontrivial) (hE:E.Countable):
    (L\E).Nontrivial:=by
  by_contra h
  have hss:(L\E).Subsingleton:=by
    intro a ha b hb
    by_contra hne
    exact h ⟨a,ha,b,hb,hne⟩
  have hCount:L.Countable:= (hss.countable.union hE).mono (by
    intro a ha
    by_cases he:a∈E
    · exact Or.inr he
    · exact Or.inl ⟨ha,he⟩)
  exact nontrivial_preconnected_not_countable hL hN hCount

/-- Nonlocal connectivity would produce an actual nondegenerate
compact continuum of bad points, and two distinct points in it with
only repelling periodic cycles and infinite critical orbit, not
separable by any finite physical cut. This is an unconditional
all-degree theorem. -/
theorem actual_bad_repelling_pair {d:ℕ} (hd:2≤d)
    (hbad:¬LocallyConnectedSpace (multibrotSet d)):
    ∃ a b:ℂ,a∈RepellingInfinite d ∧ b∈RepellingInfinite d ∧ a≠b ∧
      Indistinguishable d a b:=by
  have hNot:¬∀x:multibrotSet d,ConnectedNeighborhoods x:=fun h=>
    hbad (locallyConnectedSpace_of_connectedNeighborhoods h)
  push Not at hNot
  obtain ⟨p,hp⟩:=hNot
  have hbadp:¬Cik (multibrotSet d) p:=fun h=>hp ((cik_iff_connectedNeighborhoods p).1 h)
  obtain ⟨L,hSub,_,hLC,_,hN,hB,hCut⟩:=bad_continuum
    (actual_parameter_chart_bij_and_connected d hd).2.isPreconnected
    (isCompact_multibrotSet_of_two_le hd) p.2 hbadp one_pos
  have hTwo:=nontrivial_diff_countable hLC hN (algebraicExceptional_countable hd)
  obtain ⟨a,ha,b,hb,hne⟩:=hTwo
  have hRep (c:ℂ) (hc:c∈L\algebraicExceptional d):c∈RepellingInfinite d:=by
    have hcM: c∈multibrotSet d:=(hSub hc.1).1
    rcases actual_parameter_census hd hcM with he|hAtt|hNeu|hRep
    · exact False.elim (hc.2 he)
    · exact False.elim (hB c hc.1 ((cik_iff_connectedNeighborhoods (⟨c,hcM⟩:multibrotSet d)).2
        (actual_hyperbolic_connectedNeighborhoods hd hAtt)))
    · exact False.elim (hB c hc.1 ((cik_iff_connectedNeighborhoods (⟨c,hcM⟩:multibrotSet d)).2
        (actual_irrational_neutral_connectedNeighborhoods hd hcM hNeu)))
    · exact hRep
  exact ⟨a,b,hRep a ha,hRep b hb,hne,fun L hL hF hA hB=>hCut L hL hF a ha.1 hA b hb.1 hB⟩

/-- It is enough to separate genuine repelling infinite-orbit
parameters pairwise by closed physical cuts with finite intersection
with M. Exceptional or neutral points of their ordinary fibers need
not be removed or classified further. -/
theorem actual_multibrot_lc_of_repelling_finite_cut_separation {d:ℕ} (hd:2≤d)
    (hSep:∀a b:ℂ,a∈RepellingInfinite d→b∈RepellingInfinite d→
      Indistinguishable d a b→a=b):
    LocallyConnectedSpace (multibrotSet d):=by
  by_contra hbad
  obtain ⟨a,b,ha,hb,hne,hCut⟩:=actual_bad_repelling_pair hd hbad
  exact hne (hSep a b ha hb hCut)

/-- Finite-cut indistinguishability puts two actual Multibrot points
in the same rational closed-cut fiber, even if one point lies on a
cut endpoint. It is only the base point that is required off each
cut by the definition. -/
theorem actual_rationalFiber_mem_of_indistinguishable {d:ℕ} (hd:2≤d)
    (E:ParameterRaysCore.ExteriorData d) {a b:ℂ} (hb:b∈multibrotSet d)
    (hCut:Indistinguishable d a b):
    b∈actualRationalFiber E a:=by
  refine ⟨hb,mem_iInter₂.2 fun L hL=>?_⟩
  obtain ⟨haL,r,hr⟩:=actualRationalCuts_line hd E a L hL
  by_cases hbL:b∈L
  · exact Or.inr hbL
  · exact Or.inl (hCut L hr.1 (by rw [hr.2];exact finite_singleton _) haL hbL)

/-- Genuine rational-fiber rigidity only among the all-repelling
infinite-orbit class is a sufficient condition for actual MLC. No
full-fiber containment hypothesis. -/
theorem actual_multibrot_lc_of_repelling_rational_fiber_rigidity {d:ℕ} (hd:2≤d)
    (E:ParameterRaysCore.ExteriorData d)
    (h:∀a b:ℂ,a∈RepellingInfinite d→b∈RepellingInfinite d→
      b∈actualRationalFiber E a→a=b):
    LocallyConnectedSpace (multibrotSet d):=
  actual_multibrot_lc_of_repelling_finite_cut_separation hd fun a b ha hb hCut=>
    h a b ha hb (actual_rationalFiber_mem_of_indistinguishable hd E hb.1 hCut)

end GeneralMultibrot.ActualRepellingPairFiniteCutReduction
