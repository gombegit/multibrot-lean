/- If a lifted exterior major returns to the critical phase, the
elementary length recurrence forces its returned oriented hole
to be another major. All majors have the same ordered first image,
so both endpoints of the RETURNED critical major (and of its
critical-value image) are fixed by the actual full period. -/
module
public import GeneralMultibrot.ActualPrimitiveMajorLengthReturn
public import GeneralMultibrot.ActualPrimitivePositivePhaseGapImage
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPrimitiveAngularGapSpan GeneralMultibrot.ActualPrimitiveCriticalMajorGap
open GeneralMultibrot.ActualPrimitivePositivePhaseGapImage GeneralMultibrot.ActualPrimitiveMajorLengthReturn
namespace GeneralMultibrot.ActualPrimitivePeriodicMajorReturn
set_option maxHeartbeats 2500000

lemma actual_critical_major_endpoint_images {d:ℕ}(hd:2≤d){S T:Set ℂ}
    (hRoot:S=(fun u:ℂ=>u^d)⁻¹'T){l r:ℝ}(hlr:l≤r)(hShort:r-l<1/2)
    (hT:T⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈T)(hr:phaseAngle r∈T)
    {a b:ℝ}(G:AngleGap S a b)(hMajor:b-a=(1-(r-l))/(d:ℝ)):
    (phaseAngle a)^d=phaseAngle r∧(phaseAngle b)^d=phaseAngle l:=by
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hLen:(d:ℝ)*b-(d:ℝ)*a=1-(r-l):=by
    have h: (b-a)*(d:ℝ)=1-(r-l):=(eq_div_iff hd0.ne').1 hMajor
    linarith
  obtain ⟨k,h|h⟩:=actual_oriented_gap_representatives hlr (by linarith) hT hl hr
    (actual_critical_gap_image hd hRoot G)
  · exfalso;linarith[h.1.1,h.2.2]
  · constructor
    · rw[←phaseAngle_pow,←phaseAngle_add_int ((d:ℝ)*a) k,h.1]
    · rw[←phaseAngle_pow,←phaseAngle_add_int ((d:ℝ)*b) k,h.2,
        show l+1=l+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int]

theorem actual_periodic_returned_major {d p:ℕ}(hd:2≤d)(hp:0<p)
    {S T:Set ℂ}(hRoot:S=(fun u:ℂ=>u^d)⁻¹'T)
    {l r:ℝ}(hlr:l<r)(hShort:r-l<1/2)
    (hT:T⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈T)(hr:phaseAngle r∈T)
    (a b:ℕ→ℝ)
    (hStart:a 0=r/(d:ℝ)∧b 0=(l+1)/(d:ℝ))
    (hEnd:AngleGap S (a p) (b p))
    (hBound:∀i≤p,shortGapLength (a i) (b i)≤(1-(r-l))/(d:ℝ))
    (hLen:∀i<p,shortGapLength (a (i+1)) (b (i+1))=
      min ((d:ℝ)*shortGapLength (a i) (b i)) (1-(d:ℝ)*shortGapLength (a i) (b i)))
    (hA:∀i<p,phaseAngle (a (i+1))=(phaseAngle (a i))^d)
    (hB:∀i<p,phaseAngle (b (i+1))=(phaseAngle (b i))^d):
    b p-a p=(1-(r-l))/(d:ℝ)∧
      (phaseAngle (a p))^(d^p)=phaseAngle (a p)∧
      (phaseAngle (b p))^(d^p)=phaseAngle (b p):=by
  let t:ℝ:=(1-(r-l))/(d:ℝ)
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have ht:0<t:=div_pos (by linarith) hd0
  have htD:t<1/(d:ℝ):=(div_lt_div_iff_of_pos_right hd0).2 (by linarith)
  have hD₂:1/(d:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hdR
  have ht₂:t≤1/2:=(htD.le.trans hD₂)
  have h0:b 0-a 0=t:=by rw[hStart.1,hStart.2];dsimp[t];ring
  have h0L:shortGapLength (a 0) (b 0)=t:=by
    unfold shortGapLength
    rw[h0,min_eq_left (by linarith)]
  have hLastG:=actual_critical_gap_image hd hRoot hEnd
  have hLastBound:b p-a p≤1/(d:ℝ):=by
    apply (le_div_iff₀ hd0).2
    linarith[hLastG.le]
  have hLastL:shortGapLength (a p) (b p)=b p-a p:=min_eq_left (by linarith[hLastBound.trans hD₂])
  have hLastCases:shortGapLength (a p) (b p)=t∨
      shortGapLength (a p) (b p)≤1/(d:ℝ)-t:=by
    rw[hLastL]
    rcases actual_critical_gap_lengths hd hRoot hlr.le hShort.le hT hl hr hEnd with h|h
    · right
      have e:1/(d:ℝ)-t=(r-l)/(d:ℝ):=by dsimp[t];ring
      rwa[e]
    · exact Or.inl h
  have hFinal:=actual_major_length_return hd ht htD (fun i=>shortGapLength (a i) (b i))
    h0L hBound hLen hLastCases
  have hMajor:b p-a p=t:=hLastL.symm.trans hFinal
  have hFirstA:phaseAngle (a 1)=phaseAngle r:=by
    rw[hA 0 hp,hStart.1,←phaseAngle_pow,show (d:ℝ)*(r/(d:ℝ))=r by field_simp]
  have hFirstB:phaseAngle (b 1)=phaseAngle l:=by
    rw[hB 0 hp,hStart.2,←phaseAngle_pow,
      show (d:ℝ)*((l+1)/(d:ℝ))=l+1 by field_simp,
      show l+1=l+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int]
  have hAP:∀i≤p,phaseAngle (a i)=(phaseAngle (a 0))^(d^i):=by
    intro i
    induction i with
    | zero=>intro _;simp
    | succ i ih=>
      intro hi
      rw[hA i (by omega),ih (by omega),pow_succ (d:ℕ),pow_mul]
  have hBP:∀i≤p,phaseAngle (b i)=(phaseAngle (b 0))^(d^i):=by
    intro i
    induction i with
    | zero=>intro _;simp
    | succ i ih=>
      intro hi
      rw[hB i (by omega),ih (by omega),pow_succ (d:ℕ),pow_mul]
  obtain ⟨hAE,hBE⟩:=actual_critical_major_endpoint_images hd hRoot hlr.le hShort hT hl hr hEnd hMajor
  have hAeq:(phaseAngle (a p))^d=(phaseAngle (a 0))^d:=hAE.trans (hFirstA.symm.trans (hA 0 hp))
  have hBeq:(phaseAngle (b p))^d=(phaseAngle (b 0))^d:=hBE.trans (hFirstB.symm.trans (hB 0 hp))
  refine ⟨hMajor,?_,?_⟩
  · calc
      (phaseAngle (a p))^(d^p) = ((phaseAngle (a p))^d)^(d^(p-1)) := by
        rw[←pow_mul,←pow_succ',show p-1+1=p by omega]
      _ = ((phaseAngle (a 0))^d)^(d^(p-1)) := by rw[hAeq]
      _ = phaseAngle (a p) := by rw[←pow_mul,←pow_succ',show p-1+1=p by omega,←hAP p le_rfl]
  · calc
      (phaseAngle (b p))^(d^p) = ((phaseAngle (b p))^d)^(d^(p-1)) := by
        rw[←pow_mul,←pow_succ',show p-1+1=p by omega]
      _ = ((phaseAngle (b 0))^d)^(d^(p-1)) := by rw[hBeq]
      _ = phaseAngle (b p) := by rw[←pow_mul,←pow_succ',show p-1+1=p by omega,←hBP p le_rfl]

end GeneralMultibrot.ActualPrimitivePeriodicMajorReturn
