/- The exact full critical root relation makes the critical holes
the d sibling lifts of all critical-value holes. In particular
the d lifted exterior gaps are precisely the majors, and every
other critical gap has width at most the small arc width divided
by d. No extra gap-length hypothesis is needed. -/
module
public import GeneralMultibrot.ActualPrimitiveAngularGapSpan
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPrimitiveUnlinkedGapContainment GeneralMultibrot.ActualPrimitiveAngularGapSpan
namespace GeneralMultibrot.ActualPrimitiveCriticalMajorGap
set_option maxHeartbeats 1700000

lemma actual_critical_gap_image {d:ℕ}(hd:2≤d){S T:Set ℂ}
    (hRoot:S=(fun u:ℂ=>u^d)⁻¹'T){a b:ℝ}(G:AngleGap S a b):
    AngleGap T ((d:ℝ)*a) ((d:ℝ)*b):=by
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hRot:∀t:ℝ,phaseAngle t∈S→phaseAngle (t+1/(d:ℝ))∈S:=by
    intro t ht
    rw[hRoot] at ht ⊢
    change (phaseAngle (t+1/(d:ℝ)))^d∈T
    rw[←phaseAngle_pow,show (d:ℝ)*(t+1/(d:ℝ))=(d:ℝ)*t+1 by field_simp <;> ring,
      show (d:ℝ)*t+1=(d:ℝ)*t+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int,phaseAngle_pow]
    exact ht
  have hLength:=actual_periodic_root_gap_length hd hRot G.lt G.left G.empty
  refine ⟨mul_lt_mul_of_pos_left G.lt hd0,?_,?_,?_,?_⟩
  · have he: (d:ℝ)*(b-a)≤1:=by
      have h:=(le_div_iff₀ hd0).1 hLength
      linarith
    linarith
  · rw[phaseAngle_pow]
    have h:=G.left
    rwa[hRoot] at h
  · rw[phaseAngle_pow]
    have h:=G.right
    rwa[hRoot] at h
  · intro x hx hh
    have hs:x/(d:ℝ)∈Ioo a b:=⟨(lt_div_iff₀ hd0).2 (by linarith[hx.1]),
      (div_lt_iff₀ hd0).2 (by simpa only [mul_comm] using hx.2)⟩
    apply G.empty _ hs
    rw[hRoot]
    change (phaseAngle (x/(d:ℝ)))^d∈T
    rwa[←phaseAngle_pow,show (d:ℝ)*(x/(d:ℝ))=x by field_simp]

theorem actual_critical_gap_lengths {d:ℕ}(hd:2≤d){S T:Set ℂ}
    (hRoot:S=(fun u:ℂ=>u^d)⁻¹'T){l r:ℝ}(hlr:l≤r)(hShort:r-l≤1/2)
    (hT:T⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈T)(hr:phaseAngle r∈T)
    {a b:ℝ}(G:AngleGap S a b):
    b-a≤(r-l)/(d:ℝ)∨b-a=(1-(r-l))/(d:ℝ):=by
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  rcases actual_gap_length_inner_or_exterior hlr (by linarith) hT hl hr
    (actual_critical_gap_image hd hRoot G) with h|h
  · exact Or.inl ((le_div_iff₀ hd0).2 (by linarith))
  · exact Or.inr ((eq_div_iff hd0.ne').2 (by linarith))

lemma actual_exterior_gap_of_span {T:Set ℂ}{l r:ℝ}(hlr:l≤r)(hWidth:r<l+1)
    (hT:T⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈T)(hr:phaseAngle r∈T):
    AngleGap T r (l+1):=by
  refine ⟨hWidth,by linarith,hr,by rw[show l+1=l+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int];exact hl,?_⟩
  intro s hs h
  obtain ⟨x,hx,he⟩:=hT h
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
  have hk0:(-1:ℝ)<k:=by linarith[hx.1,hs.2]
  have hk1:(k:ℝ)<0:=by linarith[hx.2,hs.1]
  have h₀:(-1:ℤ)<k:=by exact_mod_cast hk0
  have h₁:k<0:=by exact_mod_cast hk1
  omega

theorem actual_critical_major_gap {d:ℕ}(hd:2≤d){S T:Set ℂ}
    (hRoot:S=(fun u:ℂ=>u^d)⁻¹'T){l r:ℝ}(hlr:l≤r)(hShort:r-l≤1/2)
    (hT:T⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈T)(hr:phaseAngle r∈T):
    AngleGap S (r/(d:ℝ)) ((l+1)/(d:ℝ)):=by
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  let G:=actual_exterior_gap_of_span hlr (by linarith[hShort]) hT hl hr
  refine ⟨(div_lt_div_iff_of_pos_right hd0).2 G.lt,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ hd0).2
    rw[add_mul,div_mul_cancel₀ _ hd0.ne',one_mul]
    linarith
  · rw[hRoot];change (phaseAngle (r/(d:ℝ)))^d∈T
    rwa[←phaseAngle_pow,show (d:ℝ)*(r/(d:ℝ))=r by field_simp]
  · rw[hRoot];change (phaseAngle ((l+1)/(d:ℝ)))^d∈T
    rw[←phaseAngle_pow,show (d:ℝ)*((l+1)/(d:ℝ))=l+1 by field_simp]
    exact G.right
  · intro x hx h
    have hx':(d:ℝ)*x∈Ioo r (l+1):=by
      constructor
      · have h: r<x*(d:ℝ):=(div_lt_iff₀ hd0).1 hx.1
        linarith
      · have h:x*(d:ℝ)<l+1:=(lt_div_iff₀ hd0).1 hx.2
        linarith
    exact G.empty _ hx' (by rw[phaseAngle_pow]; rw [hRoot] at h; exact h)

end GeneralMultibrot.ActualPrimitiveCriticalMajorGap
