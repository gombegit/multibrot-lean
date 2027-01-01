/- All literal integer shifts in the SAME positive-half-plane
hybrid logarithm. Thus a marked original angle may be
unwrapped to any specified actual model real representative,
with exactly the same integer on both aligned model sides. -/
module
public import GeneralMultibrot.ActualB13ContinuousExteriorCommonLog
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_common_exterior_log_all_decks {L:ℂ→ℂ}
    (hDeck:∀z∈exteriorLogHalf,L (z+2*(Real.pi:ℂ)*I)=L z+2*(Real.pi:ℂ)*I):
    ∀z∈exteriorLogHalf,∀k:ℤ,
      L (z+(k:ℂ)*(2*(Real.pi:ℂ)*I))=L z+(k:ℂ)*(2*(Real.pi:ℂ)*I):=by
  let v:ℂ:=2*(Real.pi:ℂ)*I
  have hMem(z:ℂ)(hz:z∈exteriorLogHalf)(n:ℤ):z+(n:ℂ)*v∈exteriorLogHalf:=by
    change 0<(z+(n:ℂ)*v).re
    simpa[v,add_re,mul_re,mul_im] using (show 0<z.re from hz)
  have hn:∀z∈exteriorLogHalf,∀k:ℕ,L (z+(k:ℂ)*v)=L z+(k:ℂ)*v:=by
    intro z hz k
    induction k with
    | zero=>simp
    | succ k ih=>
      have h:=hDeck (z+(k:ℂ)*v) (by simpa only[Int.cast_natCast] using hMem z hz k)
      change L ((z+(k:ℂ)*v)+v)=L (z+(k:ℂ)*v)+v at h
      rw[show z+((k+1:ℕ):ℂ)*v=(z+(k:ℂ)*v)+v by push_cast;ring,h,ih]
      push_cast
      ring
  intro z hz k
  change L (z+(k:ℂ)*v)=L z+(k:ℂ)*v
  cases k with
  | ofNat k=>exact_mod_cast hn z hz k
  | negSucc k=>
    have he:=hn (z+(Int.negSucc k:ℂ)*v) (hMem z hz (Int.negSucc k)) (k+1)
    rw[show z+(Int.negSucc k:ℂ)*v+((k+1:ℕ):ℂ)*v=z by push_cast;ring] at he
    push_cast at he ⊢
    linear_combination -he

theorem actual_shared_real_log_mark_integer_shift {L:ℂ→ℂ}
    (hDeck:∀z∈exteriorLogHalf,L (z+2*(Real.pi:ℂ)*I)=L z+2*(Real.pi:ℂ)*I)
    {A B:ℝ}(hLim:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*B:ℝ)*I)))(k:ℤ):
    Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*(A+k):ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*(B+k):ℝ)*I)):=by
  have H:=hLim.add_const ((k:ℂ)*(2*(Real.pi:ℂ)*I))
  rw[show ((2*Real.pi*B:ℝ):ℂ)*I+(k:ℂ)*(2*(Real.pi:ℂ)*I)=((2*Real.pi*(B+k):ℝ):ℂ)*I by push_cast;ring] at H
  refine H.congr' ?_
  filter_upwards[self_mem_nhdsWithin] with t ht
  have hz:((t:ℂ)+(2*Real.pi*A:ℝ)*I)∈exteriorLogHalf:=by
    change 0<((t:ℂ)+(2*Real.pi*A:ℝ)*I).re
    simpa[add_re,mul_re] using (show 0<t from ht)
  rw[show (t:ℂ)+(2*Real.pi*(A+k):ℝ)*I=((t:ℂ)+(2*Real.pi*A:ℝ)*I)+(k:ℂ)*(2*(Real.pi:ℂ)*I) by push_cast;ring,
    actual_common_exterior_log_all_decks hDeck _ hz k]

end GeneralMultibrot.ActualNormalizedFilledEnd
