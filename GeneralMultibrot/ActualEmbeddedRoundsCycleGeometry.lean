/- Complete analytic finite cycle for nested actual marked strips.
The only cycle-closure input is the geometric winding bound (as a
relative displacement at the closing end). One critical step and
the genuine two holomorphic semiconjugacies bound ALL middle arcs. -/
module
public import GeneralMultibrot.ActualMarkedRoundsCycle
public import GeneralMultibrot.ActualEmbeddedRoundsStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_marked_common_middle {m h C R:ℝ}
    (hm:0<m)(hmh:m≤h){A B:ℂ→ℂ}
    (hAd:DifferentiableOn ℂ A (S h))(hAm:MapsTo A (S h) (ball 0 1))
    (hBd:DifferentiableOn ℂ B (S h))(hBm:MapsTo B (S h) (ball 0 1))
    {x y:ℂ}(hx:x.im=h/2)(hy:y.im=h/2)(hAx:dd 0 (A x)≤C)(hBy:dd 0 (B y)≤C)
    (hR:|x.re-y.re|≤R):
    ∃z∈S h,z.im=h/2∧dd 0 (A z)≤C∧dd 0 (B z)≤C+π*R/m:=by
  have hh:=hm.trans_le hmh
  have hxS:x∈S h:=⟨by rw[hx];positivity,by rw[hx];linarith⟩
  have hyS:y∈S h:=⟨by rw[hy];positivity,by rw[hy];linarith⟩
  have H:=actual_holo_strip_distance hh hBd hBm hyS hxS
  have H':dd (cs h y) (cs h x)≤π*R/m:=by
    rw[dd_comm]
    exact (actual_strip_axis_distance hm hmh hx hy).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR Real.pi_pos.le) hm.le)
  have T:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (hBm hyS))
    (mem_ball_zero_iff.1 (hBm hxS))
  exact ⟨x,hxS,hx,hAx,by linarith⟩

theorem actual_embedded_rounds_cycle_geometry {D bound:ℕ}{m H C Bclose:ℝ}
    (hm:0<m)(hH:0<H)(hC:0≤C)(hClose0:0≤Bclose):
    ∃E:ℝ,0≤E∧∀{q:ℕ}(hq:0<q)(hqb:q≤bound)
      (h:ℕ→ℝ)(hLo:∀i≤q,m≤h i)(hHi:∀i≤q,h i≤H)
      (A B:ℕ→ℂ→ℂ)
      (EA:∀i≤q,EmbeddedMarkedStrip (h i) H (A i))
      (EB:∀i≤q,EmbeddedMarkedStrip (h i) H (B i))
      (x y:ℕ→ℂ)(hx:∀i≤q,(x i).im=h i/2)(hy:∀i≤q,(y i).im=h i/2)
      (hAx:∀i≤q,dd 0 (A i (x i))≤C)(hBy:∀i≤q,dd 0 (B i (y i))≤C)
      (e:ℕ→ℕ)(he:∀i<q,0<e i)(heD:∀i<q,e i≤D)(hCrit:∃i<q,2≤e i)
      (Φ G G':ℕ→ℂ→ℂ)
      (hG:∀i<q,DifferentiableOn ℂ (G i) (ball 0 1)∧MapsTo (G i) (ball 0 1) (ball 0 1)∧G i 0=0)
      (hG':∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0)
      (hΦ:∀i<q,DifferentiableOn ℂ (Φ i) (S (h i))∧MapsTo (Φ i) (S (h i)) (S (h (i+1)))∧
        ∀z∈S (h i),Φ i (z+(e i:ℂ))=Φ i z+1)
      (hEqA:∀i<q,∀z∈S (h i),A (i+1) (Φ i z)=G i (A i z))
      (hEqB:∀i<q,∀z∈S (h i),B (i+1) (Φ i z)=G' i (B i z))
      (hClose:|((x q).re-(y q).re)-((x 0).re-(y 0).re)|≤Bclose),
      ∀i≤q,∃z∈S (h i),z.im=h i/2∧dd 0 (A i z)≤E∧dd 0 (B i z)≤E:=by
  obtain ⟨Cround,hCr,hStep⟩:=actual_uniform_embedded_rounds_step (D:=D) hm hH hC
  let R:=3*((bound:ℝ)*Cround+Bclose)
  have hR:0≤R:=by dsimp[R];positivity
  refine ⟨C+π*R/m,by positivity,?_⟩
  intro q hq hqb h hLo hHi A B EA EB x y hx hy hAx hBy e he heD hCrit Φ G G' hG hG' hΦ hEqA hEqB hClose i hi
  let u:=fun i=>(x i).re-(y i).re
  have hS:∀i<q,|u (i+1)-u i/(e i:ℝ)|≤Cround:=by
    intro j hj
    have hj₀:=hj.le
    have hj₁: j+1≤q:=hj
    obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo (EA j hj₀)
    obtain ⟨hBd,hBm⟩:=actual_embedded_marked_strip_holo (EB j hj₀)
    obtain ⟨hGd,hGm,hG0⟩:=hG j hj
    obtain ⟨hG'd,hG'm,hG'0⟩:=hG' j hj
    obtain ⟨hΦd,hΦm,hΦp⟩:=hΦ j hj
    exact hStep (he j hj) (heD j hj) (hLo j hj₀) (hLo (j+1) hj₁) (hHi (j+1) hj₁)
      hAd hAm hBd hBm (EA (j+1) hj₁) (EB (j+1) hj₁) hGd hGm hG0 hG'd hG'm hG'0
      hΦd hΦm hΦp (hEqA j hj) (hEqB j hj) (hx j hj₀) (hy j hj₀) (hx (j+1) hj₁)
      (hy (j+1) hj₁) (hAx j hj₀) (hBy j hj₀) (hAx (j+1) hj₁) (hBy (j+1) hj₁)
  have hBound:=actual_marked_rounds_chain_bound hq hCr hClose0 u e
    (fun j hj=>he j hj) hCrit hS hClose i hi
  have hUR:|u i|≤R:=hBound.trans (by dsimp[R];gcongr)
  obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo (EA i hi)
  obtain ⟨hBd,hBm⟩:=actual_embedded_marked_strip_holo (EB i hi)
  obtain ⟨z,hz,hzi,hza,hzb⟩:=actual_marked_common_middle hm (hLo i hi) hAd hAm hBd hBm
    (hx i hi) (hy i hi) (hAx i hi) (hBy i hi) hUR
  exact ⟨z,hz,hzi,hza.trans (le_add_of_nonneg_right (by positivity :0≤π*R/m)),hzb⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
