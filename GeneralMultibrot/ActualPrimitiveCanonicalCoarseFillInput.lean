/- Source-only canonical coarse raw input: the same CompletedAnyCrossing
chosen in completeAt determines the true proper class of its canonical
tail attachment. No replacing canonical with chosen attachment. -/
module
public import GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
public import GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
public import GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim
@[expose] public section
noncomputable section
open Set Metric Topology Function unitInterval
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveRegisterRawProject (localMark)
open GeneralMultibrot.ActualPrimitiveMetricLevelFromTrim (actual_local_mark_value)
open GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput (Near)
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
namespace GeneralMultibrot.ActualPrimitiveCanonicalCoarseFillInput
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)
variable (t:ℕ)(C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (D:CrossingLevel M V κ t C)(Sh:Shells M V κ t C D)
variable (g:ℝ→ℂ)(Utop:Set ℂ)
variable (X:AnyCrossing M V κ t C D g Utop)
variable (Y:CompletedAnyCrossing M V κ t C D Sh g Utop X)
local notation "L₀"=>literalLevel M V κ t C D Sh
local notation "q"=>Y.raw
local notation "u" => Y.raw.raw
variable (hE:∀i,(P.P t).E i=disk C.E i)
def alpha(z:J):lev G L t:=⟨(u).canonical.path z,by
  change ((u).canonical.path z:ℂ) ∉ core G L t
  simpa only [Nat.zero_add] using ((u).canonical.path z).property.2⟩

theorem actual_phom_left_proper {S:Type}[TopologicalSpace S]{a b:J→S}(h:PHom a b):IsProperMap a:=by
  obtain ⟨H,hH,h0,_⟩:=h
  have hClosed:IsClosedEmbedding (Prod.mk (0:I₀) : J→I₀×J):=by
    refine ⟨isEmbedding_prodMkRight 0,?_⟩
    have he:range (Prod.mk (0:I₀) : J→I₀×J)={0}×ˢ(univ:Set J):=by
      ext z;constructor
      · rintro ⟨w,rfl⟩;simp
      · rintro ⟨h,_⟩;exact ⟨z.2,Prod.ext (mem_singleton_iff.1 h).symm rfl⟩
    rw[he];exact isClosed_singleton.prod isClosed_univ
  have he:a=H∘Prod.mk (0:I₀):=funext fun z=>(h0 z).symm
  rw[he];exact hH.comp hClosed.isProperMap

include hE in
theorem actual_canonical_coarse_class:
    PHom (inverseMap M t C.E hE∘alpha M V κ t C D Sh g Utop X Y)
      (actualGap C.E Y.a (q).proper):=by
  have hPC:=actual_attachment_pair (L₀).O (q).R C.E (L₀).B
    (localMark M t C.E C.core_eq) (L₀).sub (L₀).B_pos (L₀).sep (q).i (q).j
    ((L₀).A (q).i) ((L₀).A (q).j) ((L₀).r (q).i) ((L₀).r (q).j)
    ((L₀).shell (q).i) ((L₀).shell (q).j) ((L₀).buffer (q).i) ((L₀).buffer (q).j)
    (u).raw (u).exactPath (u).start (u).finish (u).canonical (u).chosen (phom_refl (u).proper)
  have hSame:markPath (L₀).O C.E (localMark M t C.E C.core_eq) (u).canonical.path=
      inverseMap M t C.E hE∘alpha M V κ t C D Sh g Utop X Y:=by
    funext z;apply Subtype.ext
    exact (by
      change (localMark M t C.E C.core_eq
        (GeneralMultibrot.ActualPrimitiveTrimClassReflection.fullIncl (L₀).O ((u).canonical.path z)):ℂ)=
        (inverseMap M t C.E hE (alpha M V κ t C D Sh g Utop X Y z):ℂ)
      rw [actual_local_mark_value M V κ t C,inverseMap_value]
      simp only [Nat.zero_add]
      rfl)
  rw[hSame] at hPC
  exact phom_trans hPC (q).chosenClass
include hE in
theorem actual_canonical_coarse_proper:
    IsProperMap (alpha M V κ t C D Sh g Utop X Y):=by
  have hp:=actual_phom_left_proper (actual_canonical_coarse_class M V κ t C D Sh g Utop X Y hE)
  have hEq:(inverseMap M t C.E hE).symm∘
      (inverseMap M t C.E hE∘alpha M V κ t C D Sh g Utop X Y)=alpha M V κ t C D Sh g Utop X Y:=by
    funext z;simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
  rw[←hEq];exact (inverseMap M t C.E hE).symm.isProperMap.comp hp

theorem actual_canonical_coarse_middle(s:I₀):
    (alpha M V κ t C D Sh g Utop X Y (middleAt s):ℂ)=X.γ s:=by
  change ((u).canonical.path (middleAt s):ℂ)=X.γ s
  rw[(q).middle,Y.raw_eq]

theorem actual_canonical_coarse_near_left:
    Near (fun z=>(alpha M V κ t C D Sh g Utop X Y z:ℂ)) ((Q.P t).E X.i):=by
  intro U hU hSU
  have he:M.e t (q).i=X.i:=by rw[Y.left,(M.e t).apply_symm_apply]
  exact (q).leftApproach U hU (he.symm ▸ hSU)
theorem actual_canonical_coarse_near_right:
    Near (fun z=>(alpha M V κ t C D Sh g Utop X Y (revJ z):ℂ)) ((Q.P t).E X.j):=by
  intro U hU hSU
  have he:M.e t (q).j=X.j:=by rw[Y.right,(M.e t).apply_symm_apply]
  obtain ⟨δ,hδ,hNear⟩:=(q).rightApproach U hU (he.symm ▸ hSU)
  refine ⟨δ,hδ,fun z hz=>hNear (revJ z) ?_⟩
  change 1-δ<1-(z:ℝ);linarith
end GeneralMultibrot.ActualPrimitiveCanonicalCoarseFillInput
