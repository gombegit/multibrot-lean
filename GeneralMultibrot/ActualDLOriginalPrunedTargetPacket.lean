/-
Actual original-plane prior prunings of the entire selected
earlier flower. They retain all true critical values, including
those in OTHER petals of that earlier flower, so the sewn
pruned covers have exactly the genuine relative degree.
Literal current and next absolute phase indices are retained;
no claim Tf equals the selected current bouquet.
Source-only recovery pending kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLOriginalFatPrefixAtSelected
public import GeneralMultibrot.ActualDLSelectedOuterTrees
public import GeneralMultibrot.ActualDLAutomaticPrunedMaterial
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLStageMarkedReturn GeneralMultibrot.ActualDLSelectedOuterTrees
open GeneralMultibrot.ActualDLActualTree GeneralMultibrot.ActualDLAutomaticPrunedMaterial
open GeneralMultibrot.ActualDLPhysicalFlowerAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDLRelativeTargetPhaseIndices
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4100000

/-- True absolute parent-residue containment of an entire current
flower and its earlier physical petal. -/
theorem actual_original_stage_parent_residue {d n u q:ℕ}{hd:2≤d}{c:ℂ}
    (hp:0<n)(hu:0<u)(O:MarkedReturnData d (n*u) c)(N:MarkedReturnData d ((n*u)*q) c)
    (hSub:littleFill N.L⊆littleFill O.L)(k:Fin (n*u)):
    ((criticalIter d c)^[k.val+1] ''littleFill O.L)⊆actualFlower O.L ⟨k.val%n,Nat.mod_lt _ hp⟩∧
      actualFlower N.L k⊆((criticalIter d c)^[k.val+1] ''littleFill O.L):=by
  let f:=criticalIter d c
  have hRet:=actual_return_image_little_fill hd O.L O.component O.connected O.bounded O.zero
  refine ⟨actual_value_phase_in_previous_flower hp O.L k,?_⟩
  intro z hz
  obtain ⟨a,w,hw,rfl⟩:=mem_iUnion.1 hz
  have hK:f^[a.val*(n*u)+k.val+1] ''littleFill O.L=f^[k.val+1] ''littleFill O.L:=by
    rw [show a.val*(n*u)+k.val+1=k.val+1+(n*u)*a.val by ring,
      iterate_add,image_comp,GeneralMultibrot.ActualDLPhysicalFatComponents.actual_return_cycle_image O.L hRet]
  exact hK ▸ mem_image_of_mem (f^[a.val*(n*u)+k.val+1]) (hSub hw)

/-- Actual full nontrivial positive little-fill phase, no
injective polynomial assumption. A finite fiber cannot contain
a nontrivial connected compact. -/
theorem actual_DL_little_phase_nontrivial {d n:ℕ}{hd:2≤d}{c:ℂ}(hn:0<n)
    (L:MarkedReturnData d n c)(j:ℕ):(((criticalIter d c)^[j]) ''littleFill L.L).Nontrivial:=by
  obtain ⟨_,hConn,_,hN⟩:=actual_little_fill_geometry hd hn L.L L.component L.bounded L.full L.skip L.zero
  by_contra! h
  obtain ⟨z,hz⟩:=hN.nonempty
  have hSub:littleFill L.L⊆((criticalIter d c)^[j])⁻¹'{((criticalIter d c)^[j]) z}:=by
    intro w hw
    exact mem_singleton_iff.2 (h (mem_image_of_mem _ hw) (mem_image_of_mem _ hz))
  exact (hConn.infinite_of_nontrivial hN) ((GeneralMultibrot.PrimitiveMarkedContacts.actual_iterate_finite_fiber hd c j _).subset hSub)

/-- Exact physical fat and thin pruned target geometry. These
are prunings of the actual *earlier original cap*, not just of
the chosen current flower. The retained critical-value statement
is essential for the genuine relative degree of each sewn cover. -/
structure OriginalPrunedTargets {d n p q r:ℕ}{hd:2≤d}{c:ℂ}
    (O:MarkedReturnData d p c)(N:MarkedReturnData d (p*q) c)(Z:MarkedReturnData d ((p*q)*r) c)
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(E:Set ℂ) where
  y':ℂ
  A':ℝ
  B':ℝ
  level:Level (n:=(p*q)*r) hd c y' A' B' (criticalIter d c ''littleFill Z.L)
  per:ExactPeriodicPoint d c y' (p*q)
  phaseFixed:(phaseAngle A')^(d^((p*q)*r))=phaseAngle A'
  phaseMinimal:∀l:ℕ,0<l→(phaseAngle A')^(d^l)=phaseAngle A'→(p*q)*r≤l
  Tf:Set ℂ
  Tn:Set ℂ
  fatEq:Tf=Tree F.level n k.val E
  thinEq:Tn=Tree level (p*q) ((q-1)*p+k.val) Tf
  fatGeom:IsCompact Tf∧IsConnected Tf∧IsPreconnected Tfᶜ∧Tf.Nontrivial∧Tf⊆E∧Attached hd c Tf
  thinGeom:IsCompact Tn∧IsConnected Tn∧IsPreconnected Tnᶜ∧Tn.Nontrivial∧Tn⊆Tf∧Attached hd c Tn
  fatInv:MapsTo ((criticalIter d c)^[p*q]) Tf Tf
  thinInv:MapsTo ((criticalIter d c)^[((p*q)*r)]) Tn Tn
  fatStrip:∀i:Fin (p*q),i.val%n=k.val%n→Tf∩F.level.W i⊆
    ((criticalIter d c)^[i.val]) ''(criticalIter d c ''littleFill N.L)
  thinStrip:∀i:Fin ((p*q)*r),i.val%(p*q)=((q-1)*p+k.val)%(p*q)→Tn∩level.W i⊆
    ((criticalIter d c)^[i.val]) ''(criticalIter d c ''littleFill Z.L)
  fatMaterial:∀j:ℕ,(((criticalIter d c)^[j]) ''(criticalIter d c ''littleFill N.L))∩E⊆Tf
  thinMaterial:∀j:ℕ,(((criticalIter d c)^[j]) ''(criticalIter d c ''littleFill Z.L))∩Tf⊆Tn
  retained:∀t:ℕ,E∩criticalValueSet d c t⊆Tf∧E∩criticalValueSet d c t⊆Tn
  baseRetained:actualFlower N.L k⊆Tf

/-- The selected true earlier parent phase is exactly k mod
n_prev. Build both actual pruning targets with the chosen
absolute current phase and its middle child residue. -/
theorem actual_original_pruned_targets {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (k:Fin (towerPeriod base T.q (j+2)))
    (i:Fin (towerPeriod base T.q (j+1)))
    (hParent:actualFlower Gn.R.L k⊆actualFlower Gp.R.L i):
    Nonempty (OriginalPrunedTargets (n:=towerPeriod base T.q (j+1)) Gp.R Gn.R Ga.R F k (actualFlower Gp.R.L i)):=by
  classical
  let n:=towerPeriod base T.q (j+1)
  let u:=T.q (j+1)
  let p:=towerPeriod base T.q (j+2)
  let q:=T.q (j+2)
  let r:=T.q (j+3)
  let f:=criticalIter d c
  let B:=actualFlower Gp.R.L i
  let W:=actualFlower Gn.R.L k
  let K:=f ''littleFill Gn.R.L
  let L:=f ''littleFill Ga.R.L
  let j₀:=k.val
  let j₁:ℕ:=(q-1)*p+k.val
  have hn:0<n:=Gp.per.1
  have hp:0<p:=Gn.per.1
  have hu:0<u:=by have:=(T.stage (j+1)).S.q_ge;omega
  have hq:0<q:=by have:=(T.stage (j+2)).S.q_ge;omega
  have hr:0<r:=by have:=(T.stage (j+3)).S.q_ge;omega
  have hSub:littleFill Gn.R.L⊆littleFill Gp.R.L:=by
    rw [Gn.fill,Gp.fill];exact actual_arbitrary_base_zero_nested hE T (Nat.le_succ (j+1))
  have hSub':littleFill Ga.R.L⊆littleFill Gn.R.L:=by
    rw [Ga.fill,Gn.fill];exact actual_arbitrary_base_zero_nested hE T (Nat.le_succ (j+2))
  have hOldPhase:((f^[k.val+1]) ''littleFill Gp.R.L)⊆B:=by
    obtain ⟨H,hW⟩:=actual_original_stage_parent_residue (hd:=hd) hn hu Gp.R Gn.R hSub k
    let i':Fin n:=⟨k.val%n,Nat.mod_lt _ hn⟩
    have hOther:W⊆actualFlower Gp.R.L i':=hW.trans H
    have hi:i=i':=by
      by_contra hne
      obtain ⟨z,hz⟩:=(Gn.nontrivial k).nonempty
      exact disjoint_left.1 (Gp.disjoint _ _ hne) (hParent hz) (hOther hz)
    change _ ⊆ actualFlower Gp.R.L i
    rw[hi];exact H
  have hK₀:(f^[j₀] ''K)⊆W:=by
    rw [show f^[j₀] ''K=f^[k.val+1] ''littleFill Gn.R.L by
      dsimp[K,j₀];rw[image_image];rfl]
    intro z hz
    exact mem_iUnion.2 ⟨⟨0,hq⟩,by simpa using hz⟩
  have hK₁:(f^[j₁] ''K)⊆W:=by
    rw [show f^[j₁] ''K=f^[j₁+1] ''littleFill Gn.R.L by
      dsimp[K];rw [image_image];rfl]
    intro z hz
    exact mem_iUnion.2 ⟨⟨q-1,show q-1<q by omega⟩,hz⟩
  have hLK:f^[j₁] ''L⊆f^[j₁] ''K:=image_mono (image_mono hSub')
  let S₀:=(T.stage (j+1)).S
  obtain ⟨O',x,hO,hx,hxR,⟨X⟩⟩:=actual_DL_stage_marked_return S₀ hE S₀.aInCopy hc S₀.a_ne_root
  have hOldEq:littleFill O'.L=littleFill Gp.R.L:=hO.trans Gp.fill.symm
  let X':Level (n:=p) hd c x S₀.A S₀.B (f ''littleFill Gp.R.L):=by rw [←hOldEq];exact X
  have hBA:Attached hd c B:=(actual_flower_attached_from_level hc.1 hn hu Gp.R X' hx
    (norm_ne_zero_iff.1 ((zero_lt_one.trans hxR).ne')) S₀.AP i (Gp.conn i)).2
  have hBInv:MapsTo (f^[n]) B B:=by
    have h:=GeneralMultibrot.ActualPeriodicPhysicalEndTower.actual_full_cycle_iterate_return (finRotate n) (actual_finRotate_full_cycle hn) 1 i
    rw [one_mul] at h
    simpa only [h] using actual_cycle_iterate_maps (finRotate n) (actualFlower Gp.R.L) Gp.maps n i
  let S₂:=(T.stage (j+3)).S
  obtain ⟨Z',y',hZ,hy',_,⟨Y⟩⟩:=actual_DL_stage_marked_return S₂ hE S₂.aInCopy hc S₂.a_ne_root
  have hNewEq:littleFill Z'.L=littleFill Ga.R.L:=hZ.trans Ga.fill.symm
  let Y':Level (n:=(p*q)*r) hd c y' S₂.A S₂.B L:=by rw [show L=f ''littleFill Z'.L from congrArg (fun C=>f ''C) hNewEq.symm];exact Y
  have hKnon:(f^[j₀] ''K).Nontrivial:=by
    rw [show f^[j₀] ''K=f^[j₀+1] ''littleFill Gn.R.L by dsimp[K];rw[image_image];rfl]
    exact actual_DL_little_phase_nontrivial (hd:=hd) (Nat.mul_pos hp hq) Gn.R _
  have hLnon:(f^[j₁] ''L).Nontrivial:=by
    rw [show f^[j₁] ''L=f^[j₁+1] ''littleFill Ga.R.L by dsimp[L];rw[image_image];rfl]
    exact actual_DL_little_phase_nontrivial (hd:=hd) (Nat.mul_pos (Nat.mul_pos hp hq) hr) Ga.R _
  have hDiv:n∣p*q:=⟨u*q,by dsimp[p];rw [show towerPeriod base T.q (j+2)=n*u from rfl];ring⟩
  have hDiv':p*q∣(p*q)*r:=dvd_mul_right _ _
  obtain ⟨⟨hTc,hTconn,hTf,hTn,hTE,hTA,hTm,hTInv,hTStrip,hTMat⟩,⟨hYc,hYconn,hYf,hYn,hYT,hYA,hYm,hYInv,hYStrip,hYMat⟩,hRet⟩:=actual_selected_outer_trees hc.1 F.level Y' hn hDiv hDiv'
    (Gp.compact i) ⟨(Gp.nontrivial i).nonempty,Gp.conn i⟩ (Gp.full i) (Gp.global i) hBInv hBA
    (hK₀.trans hParent) hKnon (hLK.trans (hK₁.trans hParent)) hLnon hLK
  let Tf:=Tree F.level n j₀ B
  let Tn:=Tree Y' (p*q) j₁ Tf
  have hWide:W⊆Tf:=by
    intro z hz
    obtain ⟨a,v,hv,rfl⟩:=mem_iUnion.1 hz
    let j:=a.val*p+k.val
    have hMem:f^[a.val*p+k.val+1] v∈f^[j] ''K:=by
      refine ⟨f v,mem_image_of_mem _ hv,?_⟩
      rw [←iterate_succ_apply]
    exact hTMat j ⟨hMem,hParent (mem_iUnion.2 ⟨a,mem_image_of_mem _ hv⟩)⟩
  exact ⟨⟨y',S₂.A,S₂.B,Y',hy',S₂.AP,S₂.AM,Tf,Tn,rfl,rfl,
    ⟨hTc,hTconn,hTf,hTn,hTE,hTA⟩,
    ⟨hYc,hYconn,hYf,hYn,hYT,hYA⟩,
    hTInv,hYInv,hTStrip,hYStrip,hTMat,hYMat,hRet,hWide⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
