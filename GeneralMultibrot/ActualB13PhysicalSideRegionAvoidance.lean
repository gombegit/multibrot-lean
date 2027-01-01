/- The actual full positive postcritical orbit misses the
intermediate annuli and the middle pieces of the B13 side.
This uses the real assignment of EACH orbit point to its
small round chart, the true sibling separation, and actual
parent-child inclusion. The complement is not merely a finite
postcritical prefix. -/
module
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
public import GeneralMultibrot.ActualB13PhysicalRadialPush
@[expose] public section
noncomputable section
open Set Function Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2300000

theorem actual_chart_ring_avoids_all_marks {ι:Type*}{Z:Set ℂ}
    (χ:ι→ℂ≃ₜℂ){r Λ:ℝ}(hr:1<r)(hΛ:r≤Λ)
    (hSib:∀i j:ι,i≠j→∀z,‖χ i z‖ < r → r ≤ ‖χ j z‖)
    (hMark:∀z∈Z,∃i:ι,Λ*‖χ i z‖≤1/r)
    (i:ι){z:ℂ}(h1:1/r<Λ*‖χ i z‖)(h2:‖χ i z‖<r):z∈Zᶜ:=by
  intro hz
  obtain ⟨j,hj⟩:=hMark z hz
  have hL:1≤Λ:=hr.le.trans hΛ
  have hR:1/r<1:=(div_lt_one (show 0<r by linarith)).2 hr
  have hj':‖χ j z‖≤Λ*‖χ j z‖:=le_mul_of_one_le_left (norm_nonneg _) hL
  by_cases e:j=i
  · rw[e] at hj
    exact not_le_of_gt h1 hj
  · exact not_le_of_gt h2 (hSib j i e z (show ‖χ j z‖<r from
      hj'.trans_lt (hj.trans_lt (hR.trans hr)) ))

theorem actual_chart_push_band_avoids_all_marks {ι:Type*}{Z:Set ℂ}
    (χ:ι→ℂ≃ₜℂ){r Λ:ℝ}(hr:1<r)(hΛ:r≤Λ)
    (hSib:∀i j:ι,i≠j→∀z,‖χ i z‖ < r → r ≤ ‖χ j z‖)
    (hMark:∀z∈Z,∃i:ι,Λ*‖χ i z‖≤1/r)
    (i:ι){z:ℂ}(h1:1/r<‖χ i z‖)(h2:‖χ i z‖≤1):z∈Zᶜ:=
  actual_chart_ring_avoids_all_marks χ hr hΛ hSib hMark i
    (h1.trans_le (le_mul_of_one_le_left (norm_nonneg _) (hr.le.trans hΛ))) (h2.trans_lt hr)

theorem actual_chart_child_piece_avoids_all_marks {ι κ:Type*}{Z:Set ℂ}
    (χ:ι→ℂ≃ₜℂ)(Ψ:κ→ℂ≃ₜℂ)(par:κ→ι){r Λ:ℝ}(hr:1<r)(hΛ:r≤Λ)
    (hSib:∀i j:ι,i≠j→∀z,‖χ i z‖ < r → r ≤ ‖χ j z‖)
    (hNest:∀j:κ,∀z,‖Ψ j z‖ < r → Λ*‖χ (par j) z‖≤1/r)
    (hMark:∀z∈Z,∃j:κ,Λ*‖Ψ j z‖≤1/r)
    (i:ι){z:ℂ}(h1:Λ*‖χ i z‖<r)(h2:∀j:κ,par j=i→1/r<‖Ψ j z‖):z∈Zᶜ:=by
  intro hz
  obtain ⟨j,hj⟩:=hMark z hz
  have hL:1≤Λ:=hr.le.trans hΛ
  have hR:1/r<1:=(div_lt_one (show 0<r by linarith)).2 hr
  have hΨ:‖Ψ j z‖≤Λ*‖Ψ j z‖:=le_mul_of_one_le_left (norm_nonneg _) hL
  have hχ:∀i:ι,‖χ i z‖≤Λ*‖χ i z‖:=fun i=>le_mul_of_one_le_left (norm_nonneg _) hL
  have hJ:‖Ψ j z‖<r:=hΨ.trans_lt (hj.trans_lt (hR.trans hr))
  have hN:=hNest j z hJ
  by_cases e:par j=i
  · exact not_le_of_gt (h2 j e) (hΨ.trans hj)
  · exact not_le_of_gt ( (hχ i).trans_lt h1)
      (hSib (par j) i e z ((hχ (par j)).trans_lt (hN.trans_lt (hR.trans hr))))

/-- An exterior point of the upper-piece outer boundary or
beyond lies outside EVERY selected child chart. The scale is
the REAL nesting scale, not a guessed inclusion of compacts. -/
theorem actual_chart_outer_excludes_child {χ Ψ:ℂ≃ₜℂ}{r Λ:ℝ}(hr:1<r)
    (hNest:∀z,‖Ψ z‖ < r → Λ*‖χ z‖≤1/r)
    {z:ℂ}(hz:1≤Λ*‖χ z‖):r≤‖Ψ z‖:=by
  by_contra! hn
  have h:=hNest z hn
  have hR:1/r<1:=(div_lt_one (show 0<r by linarith)).2 hr
  exact not_le_of_gt hR (hz.trans h)

theorem actual_positive_orbit_chart_ring_avoided {d:ℕ}{c:ℂ}{ι:Type*}
    (χ:ι→ℂ≃ₜℂ){r Λ:ℝ}(hr:1<r)(hΛ:r≤Λ)(i:ι)
    (hSib:∀i j:ι,i≠j→∀z,‖χ i z‖ < r → r ≤ ‖χ j z‖)
    (loc:ℕ→ι)
    (hMark:∀k:ℕ,Λ*‖χ (loc k) (criticalOrbit d c (k+1))‖≤1/r)
    {z:ℂ}(h1:1/r<Λ*‖χ i z‖)(h2:‖χ i z‖<r):
    z∈(positivePostcritical d c)ᶜ:=by
  apply actual_chart_ring_avoids_all_marks χ hr hΛ hSib _ i h1 h2
  rintro _ ⟨k,rfl⟩
  exact ⟨loc k,hMark k⟩

end GeneralMultibrot.ActualB13LandedPathClass
