/- Recovery reconstruction: literal old marked projection in the
true trimmed sewn source, exactly commutative with the same upper
frame radial inverse. -/
module
public import GeneralMultibrot.ActualALSewnUpperOuterSafety
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnThinFrameSurface GeneralMultibrot.ActualALSewnUpperFrameAtlas
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnUpperSourceProjection
set_option maxHeartbeats 1900000
variable {ι:Type}[Fintype ι]{Z Xthin:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Z N P h)(L:LowSystem H)(a:ι→ℝ)
variable (E:trimmed H L (fun _=>0)≃ₜtrimmed H L a)(hZ:trimmed H L (fun _=>0)=Z)
variable (F:Xthin→trimmed H L a)
def sourceQ:Xthin→Z:=Homeomorph.setCongr hZ∘E.symm∘F

theorem actual_sourceQ_cover(hF:IsCoveringMap F)(hFp:IsProperMap F):
  IsCoveringMap (sourceQ H L a E hZ F)∧IsProperMap (sourceQ H L a E hZ F):=
  ⟨(hF.homeomorph_comp E.symm).homeomorph_comp (Homeomorph.setCongr hZ),
    (Homeomorph.setCongr hZ).isProperMap.comp (E.symm.isProperMap.comp hFp)⟩

theorem actual_sourceQ_eq_registry {F':Xthin→trimmed H L a}
    (hEq:∀x,(F x:ℂ)=(F' x:ℂ)):
    sourceQ H L a E hZ F=sourceQ H L a E hZ F':=by
  have he:F=F':=funext fun x=>Subtype.ext (hEq x)
  rw[he]

variable {d t e p:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}
variable [LocallyPathConnectedSpace (target R)]{w:target R}
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
variable {N':Option (Fin p)→Filter ℂ}{P':Option (Fin p)→ℂ→ℂ}{h':Option (Fin p)→ℝ}
variable (H':Sys Z N' P' h')(L':LowSystem H')(a':Option (Fin p)→ℝ)
variable (E':trimmed H' L' (fun _=>0)≃ₜtrimmed H' L' a')
variable (hZ':trimmed H' L' (fun _=>0)=Z)(hY:trimmed H' L' a'⊆target R)
variable (hX:Xthin⊆source R)
variable (hEq:∀x:source R,x.val∈Xthin↔R.G x.val∈trimmed H' L' a')
variable (F':Xthin→trimmed H' L' a')(hF':∀x,(F' x:ℂ)=R.G x.val)

include hF' in
theorem actual_q_source_factor(x:upper u (trimmed H' L' a')):
    sourceQ H' L' a' E' hZ' F' (factorThin u (trimmed H' L' a') Xthin hX hEq x)=
      qFrame u H' L' a' E' hZ' hY x:=by
  simp only [sourceQ,qFrame,Function.comp_apply]
  apply congrArg (Homeomorph.setCongr hZ')
  apply congrArg E'.symm
  apply Subtype.ext
  exact (hF' _).trans (actual_thin_physical_commute u (trimmed H' L' a') Xthin hY hX hEq x)

end GeneralMultibrot.ActualALSewnUpperSourceProjection
