/- A compact HomU class test yields a genuinely marked original
physical path of the SAME canonical Arc used by the fixed density,
in either orientation. The actual pair-local labelled raw class
equivalence discharges the oriented end equality and true PHom.
The whole closed middle is the literal raw physical path. -/
module
public import GeneralMultibrot.ActualPrimitivePairLocalClassLabels
public import GeneralMultibrot.ActualPrimitiveAttachedMarkedClass
public import GeneralMultibrot.ActualPrimitiveAttachedClassMetric
@[expose] public section
noncomputable section
open Set Function Topology Metric Filter unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveAttachedMarkedClass
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
namespace GeneralMultibrot.ActualPrimitiveMarkedHomUTestPath
set_option maxHeartbeats 3500000
variable {n:ℕ}{V:Set ℂ}{G:Fin n→Set ℂ}
variable (D:PhysicalHoles V G)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain V G) (physicalF V G) P h)
variable (Ex:EndExhaustion (U:=V) (K:=G) P h)(L:LowSystem H)
variable {K X:Set ℂ}{κ:Type*}(O:ℂ≃ₜℂ){R R':ℝ}
variable (hY:Y O (K:=K)=physicalDomain V G)
variable (T:↥(Y O (K:=K))≃ₜX)(E:κ→ℂ≃ₜℂ)(B:κ→ℝ)
variable (M:↥(Kᶜ)≃ₜext E)(hX:X⊆Y O (K:=K))(idx:Fin n≃κ)
variable {i j i' j':κ}{A₀ A₁ A'₀ A'₁:ℂ≃ₜℂ}{r₀ r₁ r'₀ r'₁:ℝ}
variable (p:RawData O R T E B M hX i j A₀ A₁ r₀ r₁)
variable (q:RawData O R' T E B M hX i' j' A'₀ A'₁ r'₀ r'₁)
variable (a:Arc P h)(A:MarkedPath (Y:=physicalDomain V G) a)
variable (hAe:a.e=some (idx.symm i))(hAf:a.f=some (idx.symm j))
variable (hA:A.path=Homeomorph.setCongr hY∘p.canonical.path)
variable (hL:∀t:J,(t:ℝ)≤1/3→(q.canonical.path t:ℂ)∈P (some (idx.symm i')) '' S (L.k (some (idx.symm i'))))
variable (hR:∀t:J,2/3≤(t:ℝ)→(q.canonical.path t:ℂ)∈P (some (idx.symm j')) '' S (L.k (some (idx.symm j'))))
variable (hMid:∀t:unitInterval,(q.canonical.path (middleAt t):ℂ)=q.raw t)
variable (hPair:(i=i'∧j=j'∧PHom p.path q.path)∨(i=j'∧j=i'∧PHom p.path (q.path∘revJ)))
include D H Ex hAe hAf hA hL hR hMid hPair in
theorem actual_marked_HomU_test_path:
    ∃A':MarkedPath (Y:=physicalDomain V G) a,
      (∀t:J,(t:ℝ)≤1/3→(A'.path t:ℂ)∈P a.e '' S (L.k a.e))∧
      (∀t:J,2/3≤(t:ℝ)→(A'.path t:ℂ)∈P a.f '' S (L.k a.f))∧
      ((∀t:unitInterval,(A'.path (middleAt t):ℂ)=q.raw t)∨
        (∀t:unitInterval,(A'.path (middleAt t):ℂ)=revp q.raw t)):=by
  let Vmap:=Homeomorph.setCongr hY
  rcases hPair with ⟨he,hf,hh⟩|⟨he,hf,hh⟩
  · subst i';subst j'
    have hc:=actual_canonical_original_class O T E B M hX p q hh
    have hp:=phom_map_homeo Vmap hc
    have hph:PHom A.path (Vmap∘q.canonical.path):=hA.symm ▸ hp
    obtain ⟨A',hA'⟩:=actual_original_proper_class_marked D H Ex L a A (Vmap∘q.canonical.path) hph
    refine ⟨A',?_,?_,Or.inl ?_⟩
    · intro t ht;rw [hAe,hA'];exact hL t ht
    · intro t ht;rw [hAf,hA'];exact hR t ht
    · intro t;rw [hA'];exact hMid t
  · subst j';subst i'
    have hc:=actual_canonical_original_rev_class O T E B M hX p q hh
    have hp:=phom_map_homeo Vmap hc
    have hph:PHom A.path (Vmap∘q.canonical.path∘revJ):=hA.symm ▸ hp
    obtain ⟨A',hA'⟩:=actual_original_proper_class_marked D H Ex L a A (Vmap∘q.canonical.path∘revJ) hph
    refine ⟨A',?_,?_,Or.inr ?_⟩
    · intro t ht
      rw [hAe,hA']
      exact hR (revJ t) (by change 2/3≤1-(t:ℝ);linarith)
    · intro t ht
      rw [hAf,hA']
      exact hL (revJ t) (by change 1-(t:ℝ)≤1/3;linarith)
    · intro t
      have he:revJ (middleAt t)=middleAt (unitInterval.symm t):=Subtype.ext (by change 1-(1+(t:ℝ))/3=(1+(1-(t:ℝ)))/3;ring)
      rw [hA']
      change (q.canonical.path (revJ (middleAt t)):ℂ)=q.raw (unitInterval.symm t)
      rw [he,hMid]
end GeneralMultibrot.ActualPrimitiveMarkedHomUTestPath
#print axioms GeneralMultibrot.ActualPrimitiveMarkedHomUTestPath.actual_marked_HomU_test_path
