/-
Private general-degree Multibrot AL6.1/6.2. The uniform finite
side-index type used for the intrinsic pruning census is the
actual varying increasing ordinary real mark partition, with ZERO width
padding only. Every genuine positive-width marked rectangle
uses two ACTIVE real sides; all integers and true ordinary
accessibility marks retain the original labels. This avoids an
unverified conversion from padded intrinsic indices to physical
side picks used by simultaneous geodesic representatives.
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicWideRealization
public import GeneralMultibrot.CanonicalAccessibleSafeSelection
public import GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
public import GeneralMultibrot.CanonicalActualFiniteRayMarks

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicWideRealization
noncomputable section
namespace GeneralMultibrot.CanonicalActualPaddedSideMarks
set_option maxHeartbeats 1700000

variable {ι:Type*}{b:ℕ}(m:ι→ℕ)(r:ι→ℕ→ℝ)

def paddedLo (e:ι)(j:Fin b):ℝ:=if j.val<m e then r e j.val else r e (m e)
def paddedHi (e:ι)(j:Fin b):ℝ:=if j.val<m e then r e (j.val+1) else r e (m e)

/-- Every genuine positive-length padded interval is an actual
physical ordinary side, with the original exact real endpoints. -/
theorem actual_active_padded_side (hr:∀ (e:ι) (j:ℕ), j < m e → r e j < r e (j+1))
    {e:ι}{j:Fin b}:
    paddedLo m r e j<paddedHi m r e j↔j.val<m e:=by
  by_cases hj:j.val<m e
  · simp [paddedLo,paddedHi,hj,hr e j hj]
  · simp [paddedLo,paddedHi,hj]

/-- Complete physical active side index and its true endpoints. -/
theorem actual_padded_real_side (hr:∀ (e:ι) (j:ℕ), j < m e → r e j < r e (j+1))
    (hm:∀e,r e (m e)=r e 0+1){e:ι}{j:Fin b}
    (hj:paddedLo m r e j<paddedHi m r e j):
    ∃s:(actualIncreasingSidePartition m r hr hm).Side e,
      (actualIncreasingSidePartition m r hr hm).lo e s=paddedLo m r e j∧
      (actualIncreasingSidePartition m r hr hm).hi e s=paddedHi m r e j:=by
  have hJ: j.val<m e:=(actual_active_padded_side m r hr).mp hj
  exact ⟨⟨j.val,hJ⟩,by simp [actualIncreasingSidePartition,paddedLo,hJ],by simp [actualIncreasingSidePartition,paddedHi,hJ]⟩

/-- Actual intrinsic nontrivial wide side datum induces a real
wide HP class with both ACTIVE true ordinary side labels and
unaltered integer offsets; padding is automatically excluded by
the actual marked rectangle's bottom/top existence. -/
theorem actual_padded_nontrivial_wide_realization {Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hr:∀ (e:ι) (j:ℕ), j < m e → r e j < r e (j+1))(hm:∀e,r e (m e)=r e 0+1)
    (D:SideDatum P h b){v:ℝ→ℝ}{W:ℝ}{F G:ℂ→ℂ}(hW:5<W)
    (hv:∀x:ℝ,Tendsto D.arc.T' (𝓝[CanonicalQuadCore.S (h D.arc.f)] (x:ℂ))
      (𝓝[CanonicalQuadCore.S (h D.arc.e)] ((v x:ℂ)+h D.arc.e*I)))
    (Q:FullMarkedHPRectangle W
      (lowerMark (h D.arc.e) '' Ioo (paddedLo m r D.arc.e D.left+D.lx) (paddedHi m r D.arc.e D.left+D.lx))
      (farMark (h D.arc.e) v '' Ioo (paddedLo m r D.arc.f D.right+D.rx) (paddedHi m r D.arc.f D.right+D.rx)) F G):
    let S₀:=actualIncreasingSidePartition m r hr hm
    ∃a:S₀.Side D.arc.e,∃b':S₀.Side D.arc.f,
      S₀.lo D.arc.e a=paddedLo m r D.arc.e D.left∧S₀.hi D.arc.e a=paddedHi m r D.arc.e D.left∧
      S₀.lo D.arc.f b'=paddedLo m r D.arc.f D.right∧S₀.hi D.arc.f b'=paddedHi m r D.arc.f D.right∧
      ∃R:WideMarkedSideClass H S₀ D.arc.e,R.W=W∧
        R.right=⟨D.arc.e,a,D.lx,id,id,identityEndLift (P D.arc.e) (h D.arc.e)⟩∧
        R.left=⟨D.arc.f,b',D.rx,D.arc.T',D.arc.T,D.arc.L.symm⟩:=by
  let S₀:=actualIncreasingSidePartition m r hr hm
  have hmid:W/2∈Ioo 0 W:=⟨by linarith,by linarith⟩
  obtain ⟨_,⟨x,hx,_⟩,_⟩:=Q.rect.start _ hmid
  obtain ⟨_,⟨y,hy,_⟩,_⟩:=Q.rect.fin _ hmid
  have ha:paddedLo m r D.arc.e D.left<paddedHi m r D.arc.e D.left:=by linarith [hx.1,hx.2]
  have hb:paddedLo m r D.arc.f D.right<paddedHi m r D.arc.f D.right:=by linarith [hy.1,hy.2]
  obtain ⟨a,haL,haU⟩:=actual_padded_real_side m r hr hm ha
  obtain ⟨b',hbL,hbU⟩:=actual_padded_real_side m r hr hm hb
  have hQ:MarkedHPRectangle W
      (lowerMark (h D.arc.e) '' Ioo (S₀.lo D.arc.e a+D.lx) (S₀.hi D.arc.e a+D.lx))
      (farMark (h D.arc.e) v '' Ioo (S₀.lo D.arc.f b'+D.rx) (S₀.hi D.arc.f b'+D.rx)) F G:=by
    dsimp [S₀];rw [haL,haU,hbL,hbU];exact Q.rect
  exact ⟨a,b',haL,haU,hbL,hbU,actual_intrinsic_nontrivial_wide_realization H S₀ D.arc a b' D.lx D.rx hv (by linarith) hQ⟩

/-- Actual same-flower non-hop case. Genuine positive width
forbids padding at both ends, and the exact unwrapped turn is
preserved in the real active side pair. -/
theorem actual_padded_peripheral_wide_realization {Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hr:∀ (e:ι) (j:ℕ), j < m e → r e j < r e (j+1))(hm:∀e,r e (m e)=r e 0+1)
    (D:PeripheralDatum ι b){W:ℝ}{F G:ℂ→ℂ}(hW:5<W)
    (hsep:paddedHi m r D.endId D.left<paddedLo m r D.endId D.right+D.turn∨
      paddedHi m r D.endId D.right+D.turn<paddedLo m r D.endId D.left)
    (Q:FullMarkedHPRectangle W
      (lowerMark (h D.endId) '' Ioo (paddedLo m r D.endId D.left) (paddedHi m r D.endId D.left))
      (lowerMark (h D.endId) '' Ioo (paddedLo m r D.endId D.right+D.turn) (paddedHi m r D.endId D.right+D.turn)) F G):
    let S₀:=actualIncreasingSidePartition m r hr hm
    ∃a b':S₀.Side D.endId,
      S₀.lo D.endId a=paddedLo m r D.endId D.left∧S₀.hi D.endId a=paddedHi m r D.endId D.left∧
      S₀.lo D.endId b'=paddedLo m r D.endId D.right∧S₀.hi D.endId b'=paddedHi m r D.endId D.right∧
      ∃R:WideMarkedSideClass H S₀ D.endId,R.W=W∧
        ((R.left=⟨D.endId,a,0,id,id,identityEndLift (P D.endId) (h D.endId)⟩∧R.right=⟨D.endId,b',D.turn,id,id,identityEndLift (P D.endId) (h D.endId)⟩)∨
         (R.right=⟨D.endId,a,0,id,id,identityEndLift (P D.endId) (h D.endId)⟩∧R.left=⟨D.endId,b',D.turn,id,id,identityEndLift (P D.endId) (h D.endId)⟩)):=by
  let S₀:=actualIncreasingSidePartition m r hr hm
  have hmid:W/2∈Ioo 0 W:=⟨by linarith,by linarith⟩
  obtain ⟨_,⟨x,hx,_⟩,_⟩:=Q.rect.start _ hmid
  obtain ⟨_,⟨y,hy,_⟩,_⟩:=Q.rect.fin _ hmid
  have ha:paddedLo m r D.endId D.left<paddedHi m r D.endId D.left:=hx.1.trans hx.2
  have hb:paddedLo m r D.endId D.right<paddedHi m r D.endId D.right:=by linarith [hy.1,hy.2]
  obtain ⟨a,haL,haU⟩:=actual_padded_real_side m r hr hm ha
  obtain ⟨b',hbL,hbU⟩:=actual_padded_real_side m r hr hm hb
  have hs:S₀.hi D.endId a+(0:ℤ)<S₀.lo D.endId b'+D.turn∨S₀.hi D.endId b'+D.turn<S₀.lo D.endId a+(0:ℤ):=by
    dsimp [S₀];rw [haL,haU,hbL,hbU];simpa using hsep
  have hQ:MarkedHPRectangle W
      (lowerMark (h D.endId) '' Ioo (S₀.lo D.endId a+(0:ℤ)) (S₀.hi D.endId a+(0:ℤ)))
      (lowerMark (h D.endId) '' Ioo (S₀.lo D.endId b'+D.turn) (S₀.hi D.endId b'+D.turn)) F G:=by
    dsimp [S₀];rw [haL,haU,hbL,hbU];simpa using Q.rect
  exact ⟨a,b',haL,haU,hbL,hbU,actual_intrinsic_peripheral_wide_realization H S₀ D.endId a b' 0 D.turn hs (by linarith) hQ⟩

end GeneralMultibrot.CanonicalActualPaddedSideMarks
