/-
Exact iterated actual low ordinary return germ of a same-petal
physical return. The global real degree lift and the actual
projection identity iterate together; no extension of the local
holomorphic physical return to the whole ambient complement.
-/
module
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
public import GeneralMultibrot.ActualDLTranslatedSideCalibration

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

/-- The exact physical low return germ iterates at every ordinary
real mark. The local chart projection identity and the real
boundary limit are preserved at the same actual points. -/
theorem actual_low_germ_iterate {h:ℝ}{P F L:ℂ→ℂ}{μ:ℝ→ℝ}
    (hL:∀x:ℝ,Tendsto L (𝓝[S h] (x:ℂ)) (𝓝[S h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S h] (x:ℂ),P (L z)=F (P z)):
    ∀s:ℕ,∀x:ℝ,
      Tendsto (L^[s]) (𝓝[S h] (x:ℂ)) (𝓝[S h] ((μ^[s] x:ℝ):ℂ))∧
      (∀ᶠ z in 𝓝[S h] (x:ℂ),P (L^[s] z)=F^[s] (P z)):=by
  intro s
  induction s with
  | zero=>intro x; exact ⟨by simpa using tendsto_id,by simp⟩
  | succ s ih=>
    intro x
    obtain ⟨h₁,h₂⟩:=ih x
    have hF:∀ᶠ z in 𝓝[S h] (x:ℂ),P (L (L^[s] z))=F (P (L^[s] z)):=
      h₁.eventually (hComm (μ^[s] x))
    refine ⟨?_,?_⟩
    · simpa only [iterate_succ',Function.comp_apply] using (hL (μ^[s] x)).comp h₁
    · filter_upwards [hF,h₂] with z hz hz'
      rw [iterate_succ_apply',iterate_succ_apply',hz,hz']

/-- Exact s-fold real deck degree e^s. -/
theorem actual_real_return_iterate_degree {μ:ℝ→ℝ}{e:ℕ}
    (μp:∀x,μ (x+1)=μ x+(e:ℝ)):
    ∀s:ℕ,∀x:ℝ,μ^[s] (x+1)=μ^[s] x+((e^s:ℕ):ℝ):=by
  intro s
  induction s with
  | zero=>intro x;simp
  | succ s ih=>
    intro x
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    have h:=actual_real_return_integer_period μp (μ^[s] x) (e^s:ℤ)
    push_cast at h ⊢
    rw [h,pow_succ]

/-- The iterated true low return remains continuous and increasing
in its real ideal boundary parameter. -/
theorem actual_low_return_iterate_order {μ:ℝ→ℝ}(μc:Continuous μ)(μm:StrictMono μ)(μs:Surjective μ)
    {e:ℕ}(μp:∀x,μ (x+1)=μ x+(e:ℝ))(s:ℕ):
    Continuous (μ^[s])∧StrictMono (μ^[s])∧Surjective (μ^[s])∧
      ∀x:ℝ,μ^[s] (x+1)=μ^[s] x+((e^s:ℕ):ℝ):=
  ⟨μc.iterate s,μm.iterate s,μs.iterate s,actual_real_return_iterate_degree μp s⟩

end GeneralMultibrot.ActualDLRealAttachment
