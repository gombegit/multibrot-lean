/- Private general-degree AL5.2/6.3. Every genuine completed
marked fine gap belongs to its exact padded-but-active intrinsic
class, or is a genuine same-side/one-mark hop. Classification is
by the physical actual two-cover transition, including the exact
normalized relative integer turn for same-flower gaps. -/
module
public import GeneralMultibrot.CanonicalActualSewnGapSideClass
public import GeneralMultibrot.CanonicalActualIntrinsicClassUniqueness

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualSewnGapSideClass GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicGapAssignment
set_option maxHeartbeats 2400000

/-- Convert the true actual two-end proper gap classification
into the original intrinsic class dictionary. The complete actual
ordinary side count may vary between holes; padding occurs only
outside the active counts and is never selected. -/
theorem actual_marked_gap_intrinsic_assignment {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)(hBound:∀i,num i≤b)
    {i j:ι}{x y:ℝ}(u:Fin (num i))(v:Fin (num j))(n m:ℤ)
    (hx:x∈Ioo (r i u+n) (r i (u.val+1)+n))(hy:y∈Ioo (r j v+m) (r j (v.val+1)+m))
    {T T':ℂ→ℂ}(L:Lift (P i) (P j) (h i) (h j) T T')
    (γ:C(I,ℂ)){e:ℝ}(β:ProperIdealPath (h i) 0 e univ univ)
    (hβ0:β.path 0=(x:ℂ))(hβ:∀t∈Ioo (0:I) 1,P i (β.path t)=γ t)
    (hClass:(i=j∧e=0∧∃k:ℤ,β.path 1=((y-(k:ℝ)):ℂ)∧(∀z∈S (h i),T z=z+k))∨
      (e=h i∧Nt (h i) (h j) T∧(β.path 1).re∈Jv (h i) (h j) T∧
        Tendsto T (𝓝[S (h i)] (β.path 1)) (𝓝[S (h j)] (y:ℂ)))):
    actualTrivialOrHopRep (P:=P) (h:=h) (b:=b) (paddedLo num r) (paddedHi num r) γ∨
      ∃c:IntrinsicClass P h b,actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c γ:=by
  classical
  let u':Fin b:=⟨u.val,u.isLt.trans_le (hBound i)⟩
  let v':Fin b:=⟨v.val,v.isLt.trans_le (hBound j)⟩
  have hU:paddedLo num r i u'=r i u:=by simp[paddedLo,u',u.isLt]
  have hU':paddedHi num r i u'=r i (u.val+1):=by simp[paddedHi,u',u.isLt]
  have hV:paddedLo num r j v'=r j v:=by simp[paddedLo,v',v.isLt]
  have hV':paddedHi num r j v'=r j (v.val+1):=by simp[paddedHi,v',v.isLt]
  have hStart:(β.path 0).re∈Ioo (paddedLo num r i u'+n) (paddedHi num r i u'+n):=by
    rw [hβ0,ofReal_re,hU,hU'];exact hx
  have hFinish:y∈Ioo (paddedLo num r j v'+m) (paddedHi num r j v'+m):=by rw [hV,hV'];exact hy
  rcases hClass with ⟨he,he',k,hEnd,_⟩|⟨he,hNt,_,hLim⟩
  · subst j
    subst e
    have hEnd':(β.path 1).re∈Ioo (paddedLo num r i v'+(m-k:ℤ)) (paddedHi num r i v'+(m-k:ℤ)):=by
      rw [hEnd]
      simp only [sub_re,ofReal_re,intCast_re]
      push_cast
      exact ⟨by linarith [hFinish.1],by linarith [hFinish.2]⟩
    by_cases hh:
      (paddedLo num r i u'+n=paddedLo num r i v'+(m-k:ℤ)∧paddedHi num r i u'+n=paddedHi num r i v'+(m-k:ℤ))∨
      paddedHi num r i u'+n=paddedLo num r i v'+(m-k:ℤ)∨paddedHi num r i v'+(m-k:ℤ)=paddedLo num r i u'+n
    · exact Or.inl ⟨i,u',v',n,m-k,β,hStart,hEnd',hβ,hh⟩
    · let D:PeripheralDatum ι b:=⟨i,u',v',m-k-n⟩
      refine Or.inr ⟨Sum.inr D,n,β,hStart,?_,hβ⟩
      change (β.path 1).re∈Ioo (paddedLo num r i v'+(n+(m-k-n):ℤ)) (paddedHi num r i v'+(n+(m-k-n):ℤ))
      rwa [show n+(m-k-n)=m-k by omega]
  · subst e
    let a:Arc P h:=⟨i,j,T,T',L,hNt⟩
    let D:SideDatum P h b:=⟨a,u',v',n,m⟩
    exact Or.inr ⟨Sum.inl (Quotient.mk _ D),D,rfl,β,hStart,hβ,y,hFinish,hLim⟩

/-- Each actual completed sewn physical gap with endpoints avoiding
all marked cusps is assigned to the complete intrinsic dictionary,
using the original exact physical path and marked ordinary list. -/
theorem actual_completed_sewn_intrinsic_gap {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y K K' M M':Set ℂ}(H₀:ℂ≃ₜℂ)
    (hK:IsCompact K)(hK':IsCompact K')(hKF:K⊆filledJuliaSet d c)(hKF':K'⊆filledJuliaSet d c)
    (hMK:M⊆K)(hMK':M'⊆K')
    {φ θ φ' θ':ℂ→ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}{N:ι→Filter ℂ}
    (H:Sys Y N P h)(hY:IsOpen Y){i j:ι}
    (E:ExteriorPair (H₀ '' K) φ θ)(E':ExteriorPair (H₀ '' K') φ' θ')
    (hYK:Y⊆(H₀ '' K)ᶜ)(hYK':Y⊆(H₀ '' K')ᶜ)
    (R:ReflectedOrdinaryEnd θ (P i) (h i))(R':ReflectedOrdinaryEnd θ' (P j) (h j))
    {b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)(hBound:∀i,num i≤b)
    (hm:0<num i)(hn:0<num j)
    (hlt:∀k<num i,r i k<r i (k+1))(hlt':∀k<num j,r j k<r j (k+1))
    (hper:r i (num i)=r i 0+1)(hper':r j (num j)=r j 0+1)
    (hMarks:∀x:ℝ,x∈actualSewnRealRayMarks hd c M H₀ R↔∃v:Fin (num i),∃k:ℤ,x=r i v+k)
    (hMarks':∀x:ℝ,x∈actualSewnRealRayMarks hd c M' H₀ R'↔∃v:Fin (num j),∃k:ℤ,x=r j v+k)
    {p q:ℂ}(γ:Path p q)
    (hp:p∈H₀ '' K)(hpM:p∉H₀ '' M)(hq:q∈H₀ '' K')(hqM:q∉H₀ '' M')
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y):
    actualTrivialOrHopRep (P:=P) (h:=h) (b:=b) (paddedLo num r) (paddedHi num r) γ.toContinuousMap∨
      ∃c:IntrinsicClass P h b,actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c γ.toContinuousMap:=by
  obtain ⟨x,y,u,v,a,b',hx,hy,T,T',L,e,β,hβ0,hβ,hClass⟩:=actual_completed_sewn_gap_full_class hd hc H₀
    hK hK' hKF hKF' hMK hMK' H hY E E' hYK hYK' R R' (r i) (r j) hm hn hlt hlt' hper hper' hMarks hMarks'
    γ hp hpM hq hqM hγ
  exact actual_marked_gap_intrinsic_assignment num r hBound u v a b' hx hy L γ.toContinuousMap β hβ0 hβ hClass

end GeneralMultibrot.CanonicalActualIntrinsicGapAssignment
