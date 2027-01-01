/- Literal B8 phase records are views of the SAME full-bush chart,
based petal marks and child-complement disk. The canonical own
annular parametrization is reconstructed independently but its
physical cap and all chart identities are unchanged. Unverified. -/
module
public import GeneralMultibrot.ActualB13FullTowerAxisProvider
public import GeneralMultibrot.ActualB8PhaseData
public import GeneralMultibrot.ActualB10PhysicalOwnRing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "𝔻" => ball (0:ℂ) 1

structure FullAxisOwnRing {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{n:ℕ}{i:Fin (T.p n)}{S₀:FullAxisScales}{Hphys:ℝ}
    (V:FullTowerAxisAt T n i S₀ Hphys) where
  R:RingCoordinates 𝔻 (V.data.D₂.ψ '' V.data.B.C)
  hR:R.h=V.data.B.h
  hLiteral:∀z∈S R.h,R.P z=V.data.D₂.ψ (V.data.B.J (annularExp (-I*z)))
  hProj:∀z∈S R.h,V.data.B.Q (V.data.D₂.φ (R.P z))=V.data.B.P z
  hCap:(V.data.B.Q∘V.data.D₂.φ) '' (V.data.D₂.ψ '' V.data.B.C)=T.K n i

theorem actual_full_axis_own_ring {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{n:ℕ}{i:Fin (T.p n)}{S₀:FullAxisScales}{Hphys:ℝ}
    (V:FullTowerAxisAt T n i S₀ Hphys)(hc:c∈RepellingInfinite d):
    Nonempty (FullAxisOwnRing V):=by
  have hb:V.data.B.H (((criticalIter d c)^[T.p n]) V.data.b)∈V.data.B.C:=by
    rw[←V.data.B.HC]
    exact mem_image_of_mem _ (T.child_subset hc n i V.data.j V.data.hFb)
  obtain ⟨R,hR,hLiteral,hProj,hCap,_⟩:=actual_normalized_physical_own_ring V.data.B
    (T.flower_geometry hc n i).2.1 (T.flower_geometry hc n i).2.2.2 hb V.data.D₂
  exact ⟨⟨R,hR,hLiteral,hProj,hCap⟩⟩

def FullAxisOwnRing.toB8 {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{n:ℕ}{i:Fin (T.p n)}{S₀:FullAxisScales}{Hphys:ℝ}
    {V:FullTowerAxisAt T n i S₀ Hphys}(A:FullAxisOwnRing V)
    (hc:c∈RepellingInfinite d){m H C:ℝ}(hm:m≤S₀.m)(hH:S₀.H≤H)(hC:S₀.C≤C):
    B8PhaseData T n i m H C where
  A:=V.data.B
  phyP:=V.phyP
  phyH:=V.phyH
  phyφ:=V.phyφ
  phyθ:=V.phyθ
  b0:=V.data.B.H (((criticalIter d c)^[T.p n]) V.data.b)
  hb0:=by
    rw[←V.data.B.HC]
    exact mem_image_of_mem _ (T.child_subset hc n i V.data.j V.data.hFb)
  D:=V.data.D₂
  p:=V.data.p
  cover:=⟨V.data.hp.diff,V.data.hp.maps,V.data.hp.deriv_ne,V.data.hp.lift⟩
  R:=A.R
  hR:=A.hR
  hLiteral:=A.hLiteral
  hProj:=A.hProj
  hCap:=A.hCap
  hOuter:=by
    let j₀:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
    let z:ℂ:=(V.data.ring.h/2:ℝ)*I
    have hz:z∈S V.data.ring.h:=by simp[z,S,V.data.ring.chart.af.h_pos]
    refine ⟨V.data.l j₀ z,(V.data.hAcs j₀).maps hz,?_⟩
    rw[(V.data.hAcs j₀).proj _ hz]
    exact V.data.ring.chart.af.maps hz
  childP:=fun j=>V.data.P (some j)
  childH:=fun j=>V.data.h (some j)
  childΘ:=V.data.θ
  childEnd:=V.data.E
  g:=fun j=>(V.data.M j).L
  hHeight:=fun j=>⟨hm.trans (V.data.Dyn.heights j).1,(V.data.Dyn.heights j).2.trans hH⟩
  hNear:=fun j=>by obtain ⟨w,hw,hwi,hN⟩:=V.data.near j;exact ⟨w,hw,hwi,hN.trans hC⟩

theorem actual_uniform_scale_envelope {ι:Type*}[Fintype ι]
    (q:ι)(S₀:ι→FullAxisScales):
    ∃m H C:ℝ,0 < m∧0 < H∧0 < C∧∀j,m≤(S₀ j).m∧(S₀ j).H≤H∧(S₀ j).C≤C:=by
  classical
  let s:=∑j:ι,((S₀ j).m)⁻¹
  let H:=∑j:ι,(S₀ j).H
  let C:=∑j:ι,(S₀ j).C
  have hS:0 < s:=by
    have hQ:((S₀ q).m)⁻¹≤s:=Finset.single_le_sum
      (fun j _=>inv_nonneg.2 (S₀ j).mpos.le) (Finset.mem_univ q)
    exact (inv_pos.2 (S₀ q).mpos).trans_le hQ
  have hH:0 < H:=(S₀ q).Hpos.trans_le (Finset.single_le_sum (fun j _=>(S₀ j).Hpos.le) (Finset.mem_univ q))
  have hC:0 < C:=(S₀ q).Cpos.trans_le (Finset.single_le_sum (fun j _=>(S₀ j).Cpos.le) (Finset.mem_univ q))
  refine ⟨s⁻¹,H,C,inv_pos.2 hS,hH,hC,?_⟩
  intro j
  have hJ:((S₀ j).m)⁻¹≤s:=Finset.single_le_sum
    (fun j _=>inv_nonneg.2 (S₀ j).mpos.le) (Finset.mem_univ j)
  have hM:s⁻¹≤(S₀ j).m:=by
    have h:= (inv_le_inv₀ hS (inv_pos.2 (S₀ j).mpos)).2 hJ
    simpa using h
  exact ⟨hM,Finset.single_le_sum (fun j _=>(S₀ j).Hpos.le) (Finset.mem_univ j),
    Finset.single_le_sum (fun j _=>(S₀ j).Cpos.le) (Finset.mem_univ j)⟩

structure RetainedB8Tower {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(Hphys m H C:ℝ) where
  scales:Fin (b-1)→FullAxisScales
  full:∀n i,FullTowerAxisAt T n i (scales (relativeIndex T n)) Hphys
  own:∀n i,FullAxisOwnRing (full n i)
  envelope:∀j,m≤(scales j).m∧(scales j).H≤H∧(scales j).C≤C

def RetainedB8Tower.W {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ)(i:Fin (T.p n)):
    B8PhaseData T n i m H C:=
  (V.own n i).toB8 hc (V.envelope _).1 (V.envelope _).2.1 (V.envelope _).2.2

theorem actual_retained_B8_tower {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(hB:0 < B)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃Hphys m H C:ℝ,0 < Hphys∧0 < m∧0 < H∧0 < C∧Nonempty (RetainedB8Tower T hc Hphys m H C):=by
  classical
  obtain ⟨Hphys,hHphys,S₀,⟨V⟩⟩:=actual_tower_full_axis_family T hc hB hL0 hL
  obtain ⟨m,H,C,hm,hH,hC,hEnv⟩:=actual_uniform_scale_envelope (relativeIndex T 0) S₀
  exact ⟨Hphys,m,H,C,hHphys,hm,hH,hC,⟨⟨S₀,V,fun n i=>Classical.choice (actual_full_axis_own_ring (V n i) hc),hEnv⟩⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
