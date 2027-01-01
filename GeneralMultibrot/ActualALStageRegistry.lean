/- Complete actual time-one marked registry of a Phase A stage.
Accept any chosen genuine physical coarse/fine end systems, in
particular the systems calibrated through the actual embedded
marked model. Local bounds q and d*q come from StageStep itself.
No separate ray-count or covering hypothesis remains. -/
module
public import GeneralMultibrot.ActualALStageFineSetup
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem
public import GeneralMultibrot.ActualALRegistryFromPhysicalSystems

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALRegistryFromPhysicalSystems GeneralMultibrot.ActualALGapRegistrySelection
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALStageRegistry
set_option maxHeartbeats 1800000

variable {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}

def fineIslands (S:StageStep hd c H L a i₀):Fin (1+d*(p-1))→Set ℂ:=
  fun i=>fineHole (c:=c) (actualFlower L) (finRotate p) i₀ (S.enum i)

def finePhase (S:StageStep hd c H L a i₀):Fin (1+d*(p-1))→Fin p:=
  fun i=>fineTarget (d:=d) (finRotate p) i₀ (S.enum i)

def coarseMarkSet (S:StageStep hd c H L a i₀):Fin p→Set ℂ:=
  fun i=>{(criticalIter d c)^[i.val] a}

def fineMarkSet (S:StageStep hd c H L a i₀):Fin (1+d*(p-1))→Set ℂ:=
  fun i=>fineIslands S i∩(criticalIter d c)⁻¹'coarseMarkSet S (finePhase S i)

theorem actual_AL_stage_registry (hc:c∈multibrotSet d)(hp:3≤p)
    (S:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands S))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L)):
    ∃G:Registry hd c (Y:=physicalDomain {z|greenPotential d c z<H/(d:ℝ)} (fineIslands S))
      (Y':=physicalDomain {z|greenPotential d c z<H} (actualFlower L))
      (K:=fineIslands S) (M:=fineMarkSet S) (K':=actualFlower L) (M':=coarseMarkSet S)
      (fun i=>A.P (some i)) (fun i=>B.P (some i)) (fun i=>A.h (some i)) (fun i=>B.h (some i))
      A.refl B.refl (criticalIter d c),
      (∀i,0<G.num i)∧(∀i,G.num i≤d*q)∧(∀j,0<G.targetNum j)∧(∀j,G.targetNum j≤q)∧G.phaseMap=finePhase S:=by
  have hm:3≤1+d*(p-1):=by
    have he:2≤d*(p-1):=calc
      2=2*1:=by norm_num
      _≤d*(p-1):=Nat.mul_le_mul hd (by omega)
    omega
  exact actual_AL_registry_from_complete_physical_systems hd hc hm hp S.fineHoles S.oldHoles S.fineGlobal S.oldGlobal
    A.ext B.ext A.S B.S A.Uend B.Uend A.refl B.refl _ S.phaseMaps S.maps S.cover S.regular
    (coarseMarkSet S) (fun i=>singleton_subset_iff.mpr (S.oldMark i)) (fineMarkSet S) (fun _=>rfl)
    S.fineRayFinite S.fineRayNonempty S.oldRayFinite S.oldRayNonempty S.fineRayBound (fun i=>(S.oldRayCard i).le)

/-- Existence of the two actual full ordinary systems and the
complete marked one-step registry derived from the genuine stage. -/
theorem actual_AL_stage_systems_registry (hc:c∈multibrotSet d)(hp:3≤p)
    (S:StageStep hd c H L a i₀):
    ∃(A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands S))
      (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L)),
    ∃G:Registry hd c (Y:=physicalDomain {z|greenPotential d c z<H/(d:ℝ)} (fineIslands S))
      (Y':=physicalDomain {z|greenPotential d c z<H} (actualFlower L))
      (K:=fineIslands S) (M:=fineMarkSet S) (K':=actualFlower L) (M':=coarseMarkSet S)
      (fun i=>A.P (some i)) (fun i=>B.P (some i)) (fun i=>A.h (some i)) (fun i=>B.h (some i))
      A.refl B.refl (criticalIter d c),
      (∀i,0<G.num i)∧(∀i,G.num i≤d*q)∧(∀j,0<G.targetNum j)∧(∀j,G.targetNum j≤q)∧G.phaseMap=finePhase S:=by
  obtain ⟨A⟩:=actual_AL_physical_marked_end_system S.fineHoles S.fineBound S.fineSimply S.fineConn S.fineFull S.fineNontrivial
  obtain ⟨B⟩:=actual_AL_physical_marked_end_system S.oldHoles S.oldBound S.oldSimply S.oldConn S.oldFull S.oldNontrivial
  obtain ⟨G,hG⟩:=actual_AL_stage_registry hc hp S A B
  exact ⟨A,B,G,hG⟩

end GeneralMultibrot.ActualALStageRegistry
