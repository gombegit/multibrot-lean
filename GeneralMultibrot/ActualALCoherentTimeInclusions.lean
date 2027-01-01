/- Genuine earlier inclusions on the SAME family of chosen filled
ends. The compact marked anchor forces composition; no global
injectivity of the sewn physical projection.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALCoherentTimeTower
public import GeneralMultibrot.ActualFilledReturnCommutation

@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualFilledReturnCommutation
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPhaseAFlowerGrowth
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 1600000

theorem actual_AL_inclusion_composition {Y₀ Y₁ Y₂ K₀ K₁ K₂:Set ℂ}
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)(A₂:FilledEnd Y₂ K₂)
    (J₁:NestedInclusion A₁ A₀)(J₂:NestedInclusion A₂ A₁)(J:NestedInclusion A₂ A₀)
    (hK:K₀⊆K₁)(hK₁:K₁⊆K₂)(hN:K₀.Nonempty):
    EqOn (J₁.G∘J₂.G) J.G A₂.D:=by
  obtain ⟨x,hx⟩:=hN
  have hxD:A₂.H x∈A₂.D:=A₂.CD (A₂.HC ▸ mem_image_of_mem _ (hK₁ (hK hx)))
  have h₂:J₂.G (A₂.H x)=A₁.H x:=J₂.phys x (J₂.KO (hK hx))
  have h₁:J₁.G (A₁.H x)=A₀.H x:=J₁.phys x (J₁.KO hx)
  have hJ:J.G (A₂.H x)=A₀.H x:=J.phys x (J.KO hx)
  have hX:A₀.H x∈A₀.C:=A₀.HC ▸ mem_image_of_mem _ hx
  refine actual_filled_marked_compositions_equal A₀ A₂.Dsimply.isPathConnected.isConnected.isPreconnected
      (J₁.diff.continuousOn.comp J₂.diff.continuousOn J₂.maps) J.diff.continuousOn
      (J₁.maps.comp J₂.maps) ?_ hxD ?_ ?_
  · intro z hz
    change A₀.Q (J₁.G (J₂.G z))=A₀.Q (J.G z)
    rw [J₁.rel _ (J₂.maps hz),J₂.rel _ hz,J.rel _ hz]
  · change J₁.G (J₂.G (A₂.H x))∈A₀.C
    rwa [h₂,h₁]
  · rwa [hJ]

variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}

theorem StageCyclicData.returnsCenter (G:StageCyclicData T j)(t:ℕ):
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*t])
      (actualFlower G.R.L G.center) (actualFlower G.R.L G.center):=by
  have hr:=actual_full_cycle_iterate_return (finRotate (towerPeriod base T.q (j+1)))
    (actual_finRotate_full_cycle G.per.1) t G.center
  rw [Nat.mul_comm] at hr
  simpa only [hr] using actual_cycle_iterate_maps (finRotate (towerPeriod base T.q (j+1)))
    (actualFlower G.R.L) G.maps (towerPeriod base T.q (j+1)*t) G.center

theorem StageCyclicData.zero_mem (G:StageCyclicData T j)(t:ℕ):(0:ℂ)∈G.K t:=by
  rw [G.K_eq]
  exact mem_connectedComponentIn (G.returnsCenter t G.centerZero)

theorem StageCyclicData.nested_caps (G:StageCyclicData T j){r l:ℕ}(h:r≤l):G.K r⊆G.K l:=by
  let p:=towerPeriod base T.q (j+1)
  let f:=criticalIter d c
  let C:=actualFlower G.R.L G.center
  have hSub:(f^[p*r])⁻¹'C⊆(f^[p*l])⁻¹'C:=by
    intro z hz
    change f^[p*l] z∈C
    have he:p*l=p*(l-r)+p*r:=by rw [←Nat.mul_add,Nat.sub_add_cancel h]
    rw [he,iterate_add_apply]
    exact G.returnsCenter (l-r) hz
  rw [G.K_eq,G.K_eq]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (G.returnsCenter r G.centerZero))
    ((connectedComponentIn_subset _ _).trans hSub)

variable {G:StageCyclicData T j}{V:Set ℂ}{A₀:FilledEnd (G.Y V 0) (G.K 0)}

/-- Arbitrary earlier inclusion in the actual same family, with
the arithmetic index identification only. -/
def CoherentTimeTower.incAt (C:CoherentTimeTower G V A₀)(r l:ℕ)(h:r≤l):
    NestedInclusion (C.A l) (C.A r):=by
  have hIdx : r+(l-r)=l := by omega
  exact Eq.ndrec (motive := fun j => NestedInclusion (C.A j) (C.A r)) (C.inc r (l-r)) hIdx

theorem CoherentTimeTower.incAt_comp (C:CoherentTimeTower G V A₀){r k l:ℕ}(h₀:r≤k)(h₁:k≤l):
    EqOn ((C.incAt r k h₀).G∘(C.incAt k l h₁).G) (C.incAt r l (h₀.trans h₁)).G (C.A l).D:=
  actual_AL_inclusion_composition (C.A r) (C.A k) (C.A l)
    (C.incAt r k h₀) (C.incAt k l h₁) (C.incAt r l (h₀.trans h₁))
    (G.nested_caps h₀) (G.nested_caps h₁) ⟨0,G.zero_mem r⟩

end GeneralMultibrot.ActualALMeasuredSelection
