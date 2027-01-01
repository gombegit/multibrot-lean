/- The ordinary lower mark of an actual completed proper
vertical is in the complete genuine sorted noncusp ray-free
side, on the already chosen real mark list (no re-sorting).
Use exact physical end approach, not phase modulo an
independently chosen deck. Recovered source awaiting check. -/
module
public import GeneralMultibrot.CanonicalActualGapSideLabels
public import GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint
public import GeneralMultibrot.CanonicalActualConsecutivePaddedMarks

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSewnSmallGapEndpoint GeneralMultibrot.CanonicalActualConsecutivePaddedMarks
open GeneralMultibrot.CanonicalActualSortedDeckIndex GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000

/-- The already fixed complete finite list covers every
nonmark by a strict real gap, with integer turn. -/
theorem actual_AL_fixed_sorted_free_side {m:ℕ}(hm:0<m)(r:ℕ→ℝ)
    (hlt:∀j<m,r j<r (j+1))(hper:r m=r 0+1){M:Set ℝ}
    (hMark:∀x:ℝ,x∈M↔∃i:Fin m,∃n:ℤ,x=r i+n)
    {x:ℝ}(hx:x∉M):
    ∃j:Fin m,∃n:ℤ,x∈Ioo (r j+n) (r (j+1)+n)∧
      (r j+n∈M∧r (j+1)+n∈M∧Disjoint M (Ioo (r j+n) (r (j+1)+n)))∧
      (2≤m → r (j+1)+n<r j+n+1):=by
  obtain ⟨n,hn,hn'⟩:=GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip.shifted_fundamental (r 0) x
  let z:=x-(n:ℝ)
  have hz:z∈Ico (r 0) (r 0+1):=⟨by dsimp[z];linarith,by dsimp[z];push_cast at hn';linarith⟩
  have hCut(i:ℕ)(hi:i<m):z≠r i:=by
    intro he
    exact hx ((hMark x).mpr ⟨⟨i,hi⟩,n,by dsimp[z] at he;linarith⟩)
  obtain ⟨j,hj⟩:=sorted_phase_interval hm r hlt hper hz hCut
  have hI:x∈Ioo (r j+n) (r (j+1)+n):=⟨by dsimp[z] at hj;linarith[hj.1],by dsimp[z] at hj;linarith[hj.2]⟩
  let M':Unit→Set ℝ:=fun _=>M
  have hCC:ConsecutiveRealMarked M (r j+n) (r (j+1)+n):=by
    have hJ:=actual_padded_interval_consecutive (b:=m) (fun _:Unit=>m) (fun _=>r)
      (fun _=>hlt) (fun _=>hper) (M:=M') (fun _=>hMark) (e:=()) (u:=j) (n:=n) (x:=x)
      (by simpa [paddedLo,paddedHi,j.isLt] using hI)
    simpa [M',paddedLo,paddedHi,j.isLt] using hJ
  refine ⟨j,n,hI,⟨hCC.1,hCC.2.1,hCC.2.2.symm⟩,?_⟩
  intro hm2
  have hMono {i k:ℕ}(hi:i≤k)(hk:k≤m):r i≤r k:=by
    rcases hi.eq_or_lt with he|he
    · rw [he]
    · exact (actual_sorted_mark_strict r hlt hk he).le
  by_cases hJ:j.val=0
  · have hR:=actual_sorted_mark_strict r hlt (j:=m) le_rfl (show j.val+1<m by omega)
    rw [hper] at hR
    change r (j.val+1)+(n:ℝ)<r j.val+(n:ℝ)+1
    rw [hJ] at *
    linarith
  · have hR:=actual_sorted_mark_strict r hlt j.isLt.le (show 0<j.val by omega)
    have hUp:=hMono (i:=j.val+1) (k:=m) (by omega) le_rfl
    rw [hper] at hUp
    linarith

theorem actual_AL_proper_vertical_mark_interval {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y K M:Set ℂ}{φ θ P:ℂ→ℂ}{h f:ℝ}
    (E:ExteriorPair K φ θ)(A:AF Y (𝓝ˢ K) P h)(R:ReflectedOrdinaryEnd θ P h)
    (hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hMK:M⊆K)(hYK:Y⊆Kᶜ)
    {J L:Set ℝ}(β:ProperIdealPath h 0 f J L){p q:ℂ}(γ:Path p q)
    (hp:p∈K)(hpNo:p∉M)(hγ:∀t∈Ioo (0:I) 1,P (β.path t)=γ t)
    {m:ℕ}(hm:0<m)(r:ℕ→ℝ)(hlt:∀j<m,r j<r (j+1))(hper:r m=r 0+1)
    (hMark:∀x:ℝ,x∈actualRealRayMarks hd c M R↔∃i:Fin m,∃n:ℤ,x=r i+n):
    ∃j:Fin m,∃n:ℤ,(β.path 0).re∈Ioo (r j+n) (r (j+1)+n)∧
      (r j+n∈actualRealRayMarks hd c M R∧r (j+1)+n∈actualRealRayMarks hd c M R∧
        Disjoint (actualRealRayMarks hd c M R) (Ioo (r j+n) (r (j+1)+n)))∧
      (2≤m → r (j+1)+n<r j+n+1):=by
  have hP:=actual_proper_low_start_phase E A R β γ hγ
  have hx:=actual_gap_start_not_real_ray_mark hd hc E hK hKF hMK R γ hp hpNo
    (fun t ht=>hYK (by rw [←hγ t ht];exact A.maps (β.interior t ht))) hP
  exact actual_AL_fixed_sorted_free_side hm r hlt hper hMark hx

end GeneralMultibrot.ActualALMeasuredSelection
