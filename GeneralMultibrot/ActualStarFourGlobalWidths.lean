/-
Private general-degree Multibrot. Complete S5 global common star lift
and the exact product bound for the two whole canonical flower-class
rectangles. Actual local flower sectors determine global lifted ends
by one chosen cover sheet, not by independent schematic ideal order.
-/
module
public import GeneralMultibrot.ActualGlobalFlowerWidth

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.ActualStarGlobalCoverMark
open GeneralMultibrot.ActualDiskInclusionAlternation GeneralMultibrot.ActualGlobalFlowerLineOrder
open GeneralMultibrot.ActualGlobalFlowerWidth GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDiskRectangleExistence (chi_real_norm)
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.SatelliteTwoCoords (chi)
noncomputable section
namespace GeneralMultibrot.ActualStarFourGlobalWidths
set_option maxHeartbeats 2200000

/-- Actual physical annular lower sector data attached to one genuine
normalized star disk. All fields are geometric or analytic data
already constructed by Phase A and the global actual end charts. -/
structure AttachedSide (Y D:Set ℂ)(ψ:ℂ→ℂ)(P:ℂ→ℂ)(h:ℝ) where
  K:Set ℂ
  Ω:Set ℂ
  φ:ℂ→ℂ
  θ:ℂ→ℂ
  R:ℂ→ℂ
  r:ℝ
  a:ℝ
  b:ℝ
  s:ℝ
  exterior:ExteriorPair K φ θ
  missed:Y⊆Kᶜ
  reflected:ReflectedOrdinaryEnd θ P h
  ann:AnnularStripCover r (Ω\K) R
  low:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip r,z.re<ε→R z∈O
  inside:R '' cutSector r a b⊆D
  side:s∈Ioo a b
  germ:SideGerm (ψ ∘ R) r a b s

def AttachedSide.mark {Y D:Set ℂ}{ψ P:ℂ→ℂ}{h:ℝ}(A:AttachedSide Y D ψ P h):ℂ:=
  A.germ.F ((A.s:ℂ)*I)

/-- Actual four-side global transfer: one fixed Sys covering lift of
the true Δ_x determines ALL four global end transitions at once.
For the two opposite pairs, EVERY two genuine full canonical Rec
rectangles have width product at most one. -/
theorem actual_four_attached_sides_global_widths {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(base:ι){D:Set ℂ}(hD:IsOpen D)(hDY:D⊆Y)
    {ψ:ℂ→ℂ}{x:ℂ}(hψ:TauCeti.IsNormalizedRiemannMapOn ψ D x)
    (e:Fin 4→ι)(he:Injective e)(A:∀i:Fin 4,AttachedSide Y D ψ (P (e i)) (h (e i)))
    (hOrder:∃a b c d:ℝ,phaseAngle a=(A 0).mark∧phaseAngle b=(A 1).mark∧
      phaseAngle c=(A 2).mark∧phaseAngle d=(A 3).mark∧
      a<b∧a<c∧a<d∧b<a+1∧c<a+1∧d<a+1∧((b<c∧c<d)∨(d<c∧c<b))) :
    ∃ L:ℂ→ℂ,∃T T':Fin 4→ℂ→ℂ,
      ∃W:∀i:Fin 4,Lift (P (e i)) (P base) (h (e i)) (h base) (T i) (T' i),
      ∃v:Fin 4→ℝ,
      DifferentiableOn ℂ L disk∧MapsTo L disk (S (h base))∧(∀z∈D,P base (L (ψ z))=z)∧
      (∀i:Fin 4,Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (A i).mark)
        (𝓝 (chi ((hpEndMark H (W i) (v i):ℝ):ℂ))))∧
      RealLinked (hpEndMark H (W 0) (v 0)) (hpEndMark H (W 2) (v 2))
        (hpEndMark H (W 1) (v 1)) (hpEndMark H (W 3) (v 3))∧
      ∀ (C:Rec (global_pair_arc H (W 0) (W 2) (he.ne (by decide : (0:Fin 4)≠2))))
        (E:Rec (global_pair_arc H (W 1) (W 3) (he.ne (by decide : (1:Fin 4)≠3)))),
        C.W*E.W≤1 := by
  obtain ⟨L,hLd,hLm,hLz,hGd,hGm,hGi⟩:=actual_star_global_cover_embedding H base hD hDY hψ
  have hEach(i:Fin 4):∃T T':ℂ→ℂ,∃ W:Lift (P (e i)) (P base) (h (e i)) (h base) T T',∃v:ℝ,
      Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (A i).mark)
        (𝓝 (chi ((hpEndMark H W v:ℝ):ℂ))):=
    actual_star_sector_global_mark H base (e i) hψ hLd hLm hLz (A i).exterior (A i).missed
      (A i).reflected (A i).ann (A i).low (A i).inside (A i).side (A i).germ
  choose T T' W v hLim using hEach
  let m:=fun i:Fin 4=>hpEndMark H (W i) (v i)
  let n:=fun i:Fin 4=>chi ((m i:ℝ):ℂ)
  have hNorm(i:Fin 4):‖n i‖=1:=chi_real_norm _
  have hRne {i j:Fin 4}(hij:i≠j):m i≠m j:=by
    intro hEq
    have hi:m i∈wholeLine H (W i):=mem_range_self (v i)
    have hj:m j∈wholeLine H (W j):=mem_range_self (v j)
    exact disjoint_left.1 (distinct_wholeLines_disjoint H (W i) (W j) (he.ne hij)) hi (by rw [hEq];exact hj)
  have hNe {i j:Fin 4}(hij:i≠j):n i≠n j:=fun he=>hRne hij (chi_real_injective he)
  have hn01:=hNe (by decide : (0:Fin 4)≠1)
  have hn02:=hNe (by decide : (0:Fin 4)≠2)
  have hn03:=hNe (by decide : (0:Fin 4)≠3)
  have hn12:=hNe (by decide : (1:Fin 4)≠2)
  have hn13:=hNe (by decide : (1:Fin 4)≠3)
  have hn23:=hNe (by decide : (2:Fin 4)≠3)
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hb1,hc1,hd1,hO⟩:=hOrder
  have hLa:Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (phaseAngle a)) (𝓝 (n 0)):=ha.symm ▸ hLim 0
  have hLb:Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (phaseAngle b)) (𝓝 (n 1)):=hb.symm ▸ hLim 1
  have hLc:Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (phaseAngle c)) (𝓝 (n 2)):=hc.symm ▸ hLim 2
  have hLd':Tendsto (chi ∘ se (h base) ∘ L) (𝓝[disk] (phaseAngle d)) (𝓝 (n 3)):=hd.symm ▸ hLim 3
  have hTarget:∃α β γ δ:ℝ,phaseAngle α=n 0∧phaseAngle β=n 1∧phaseAngle γ=n 2∧phaseAngle δ=n 3∧
      α<β∧α<γ∧α<δ∧β<α+1∧γ<α+1∧δ<α+1∧((β<γ∧γ<δ)∨(δ<γ∧γ<β)):=by
    rcases hO with ⟨hbc,hcd⟩|⟨hdc,hcb⟩
    · exact actual_inclusion_preserves_alternation hGd.continuousOn hGm hGi hab hbc hcd hd1
        (hNorm 0) (hNorm 1) (hNorm 2) (hNorm 3) hn01 hn02 hn03 hn12 hn13 hn23 hLa hLb hLc hLd'
    · obtain ⟨α,δ,γ,β,hα,hδ,hγ,hβ,hαδ,hαγ,hαβ,hδ1,hγ1,hβ1,hO⟩:=
        actual_inclusion_preserves_alternation hGd.continuousOn hGm hGi had hdc hcb hb1
          (hNorm 0) (hNorm 3) (hNorm 2) (hNorm 1) hn03 hn02 hn01 hn23.symm hn13.symm hn12.symm hLa hLd' hLc hLb
      exact ⟨α,β,γ,δ,hα,hβ,hγ,hδ,hαβ,hαγ,hαδ,hβ1,hγ1,hδ1,hO.symm⟩
  have hReal:RealLinked (m 0) (m 2) (m 1) (m 3):=real_linked_of_actual_circle
    (hRne (by decide : (0:Fin 4)≠2)) (hRne (by decide : (0:Fin 4)≠1))
    (hRne (by decide : (0:Fin 4)≠3)) (hRne (by decide : (2:Fin 4)≠1))
    (hRne (by decide : (2:Fin 4)≠3)) (hRne (by decide : (1:Fin 4)≠3)) hTarget
  refine ⟨L,T,T',W,v,hLd,hLm,hLz,hLim,hReal,?_⟩
  intro C E
  exact actual_linked_whole_flower_widths H (W 0) (W 1) (W 2) (W 3)
    (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide)) (he.ne (by decide))
    (v 0) (v 1) (v 2) (v 3) hReal C E

end GeneralMultibrot.ActualStarFourGlobalWidths
