/- Actual gap classification retains BOTH literal inner end labels
and strict peripheral non-hop separation, not only an existential
unmarked class inferred from the path. Reconstructed source pending
fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALLightLiteralSmoothClass
public import GeneralMultibrot.CanonicalActualIntrinsicGapAssignment
public import GeneralMultibrot.CanonicalActualFiniteRayMarks

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualSewnGapSideClass GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.CanonicalActualIntrinsicClassUniqueness
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2400000

variable {p b:ℕ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}

def InnerMarkedClass (c:IntrinsicClass P h b):Prop:=
  match c with
  | Sum.inl q=>∃D:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) D=q∧D.arc.e≠none∧D.arc.f≠none
  | Sum.inr D=>D.endId≠none

def InnerEssentialClass (num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)(c:IntrinsicClass P h b):Prop:=
  InnerMarkedClass c∧EssentialMarkedPair num r c

def InnerTrivialOrHopRep (l u:Option (Fin p)→Fin b→ℝ)(γ:C(I,ℂ)):Prop:=
  ∃e:Option (Fin p),e≠none∧∃a a':Fin b,∃n m:ℤ,∃β:ProperIdealPath (h e) 0 0 univ univ,
    (β.path 0).re∈Ioo (l e a+n) (u e a+n)∧
    (β.path 1).re∈Ioo (l e a'+m) (u e a'+m)∧
    (∀t∈Ioo (0:I) 1,P e (β.path t)=γ t)∧
    ((l e a+n=l e a'+m∧u e a+n=u e a'+m)∨u e a+n=l e a'+m∨u e a'+m=l e a+n)

theorem InnerTrivialOrHopRep.toHop {l u:Option (Fin p)→Fin b→ℝ}{γ:C(I,ℂ)}
    (hRep:InnerTrivialOrHopRep (P:=P) (h:=h) l u γ):
    actualTrivialOrHopRep (P:=P) (h:=h) l u γ:=by
  obtain ⟨e,he,h⟩:=hRep
  exact ⟨e,h⟩

/-- A dummy width-one outer mark only pads the formal index type;
actual tested gaps always use physical inner ends. -/
def optionMarkNum (num:Fin p→ℕ):Option (Fin p)→ℕ:=
  fun e=>e.elim 1 num

def optionMarkList (r:Fin p→ℕ→ℝ):Option (Fin p)→ℕ→ℝ:=
  fun e=>e.elim (fun v=>(v:ℝ)) r

theorem option_marks_strict {num:Fin p→ℕ}{r:Fin p→ℕ→ℝ}
    (hr:∀i j,j<num i → r i j<r i (j+1)):
    ∀e j,j<optionMarkNum num e → optionMarkList r e j<optionMarkList r e (j+1):=by
  intro e j hj
  cases e with
  | none=>simp [optionMarkNum,optionMarkList]
  | some i=>exact hr i j hj

theorem option_marks_turn {num:Fin p→ℕ}{r:Fin p→ℕ→ℝ}
    (hr:∀i,r i (num i)=r i 0+1):
    ∀e,optionMarkList r e (optionMarkNum num e)=optionMarkList r e 0+1:=by
  intro e;cases e with
  | none=>norm_num [optionMarkNum,optionMarkList]
  | some i=>exact hr i

/-- Strict nonhop separation follows from the actual side
partition and exact same/adjacent interval exclusion. -/
theorem actual_AL_nonhop_padded_strict
    (num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)
    (hr:∀e j,j<num e → r e j<r e (j+1))(hper:∀e,r e (num e)=r e 0+1)
    (e:Option (Fin p))(i j:Fin b)(n m:ℤ)
    (hi:paddedLo num r e i<paddedHi num r e i)(hj:paddedLo num r e j<paddedHi num r e j)
    (hNo:¬((paddedLo num r e i+n=paddedLo num r e j+m∧paddedHi num r e i+n=paddedHi num r e j+m)∨
      paddedHi num r e i+n=paddedLo num r e j+m∨paddedHi num r e j+m=paddedLo num r e i+n)):
    paddedHi num r e i+n<paddedLo num r e j+m∨paddedHi num r e j+m<paddedLo num r e i+n:=by
  by_contra! h
  have hn:paddedHi num r e i+n≠paddedLo num r e j+m:=fun he=>hNo (Or.inr (Or.inl he))
  have hm:paddedHi num r e j+m≠paddedLo num r e i+n:=fun he=>hNo (Or.inr (Or.inr he))
  have hlt:max (paddedLo num r e i+n) (paddedLo num r e j+m)<
      min (paddedHi num r e i+n) (paddedHi num r e j+m):=
    max_lt_iff.mpr ⟨lt_min (by linarith) (lt_of_le_of_ne h.2 (Ne.symm hm)),
      lt_min (lt_of_le_of_ne h.1 (Ne.symm hn)) (by linarith)⟩
  let x:ℝ:=(max (paddedLo num r e i+n) (paddedLo num r e j+m)+
      min (paddedHi num r e i+n) (paddedHi num r e j+m))/2
  have hx₁:x∈Ioo (paddedLo num r e i+n) (paddedHi num r e i+n):=by
    dsimp [x];exact ⟨by linarith [le_max_left (paddedLo num r e i+n) (paddedLo num r e j+m)],
      by linarith [min_le_left (paddedHi num r e i+n) (paddedHi num r e j+m)]⟩
  have hx₂:x∈Ioo (paddedLo num r e j+m) (paddedHi num r e j+m):=by
    dsimp [x];exact ⟨by linarith [le_max_right (paddedLo num r e i+n) (paddedLo num r e j+m)],
      by linarith [min_le_right (paddedHi num r e i+n) (paddedHi num r e j+m)]⟩
  obtain ⟨he,hnm⟩:=actual_padded_overlap_unique num r hr hper hx₁ hx₂
  subst j;subst m
  exact hNo (Or.inl ⟨rfl,rfl⟩)

theorem actual_AL_inner_marked_gap_assignment {p:ℕ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    {b:ℕ}(num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)(hBound:∀i,num i≤b)
    (hr:∀(i:Option (Fin p))(j:ℕ),j<num i → r i j<r i (j+1))(hper:∀i,r i (num i)=r i 0+1)
    {i j:Option (Fin p)}(hi:i≠none)(hj:j≠none){x y:ℝ}(u:Fin (num i))(v:Fin (num j))(n m:ℤ)
    (hx:x∈Ioo (r i u+n) (r i (u.val+1)+n))(hy:y∈Ioo (r j v+m) (r j (v.val+1)+m))
    {T T':ℂ→ℂ}(L:Lift (P i) (P j) (h i) (h j) T T')
    (γ:C(I,ℂ)){e:ℝ}(β:ProperIdealPath (h i) 0 e univ univ)
    (hβ0:β.path 0=(x:ℂ))(hβ:∀t∈Ioo (0:I) 1,P i (β.path t)=γ t)
    (hClass:(i=j∧e=0∧∃k:ℤ,β.path 1=((y-(k:ℝ)):ℂ)∧(∀z∈S (h i),T z=z+k))∨
      (e=h i∧Nt (h i) (h j) T∧(β.path 1).re∈Jv (h i) (h j) T∧
        Tendsto T (𝓝[S (h i)] (β.path 1)) (𝓝[S (h j)] (y:ℂ)))):
    InnerTrivialOrHopRep (P:=P) (h:=h) (b:=b) (paddedLo num r) (paddedHi num r) γ∨
      ∃c:IntrinsicClass P h b,InnerEssentialClass num r c∧actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c γ:=by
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
    · exact Or.inl ⟨i,hi,u',v',n,m-k,β,hStart,hEnd',hβ,hh⟩
    · let D:PeripheralDatum (Option (Fin p)) b:=⟨i,u',v',m-k-n⟩
      have hSep:=actual_AL_nonhop_padded_strict num r hr hper i u' v' n (m-k)
        (by linarith [hStart.1,hStart.2]) (by linarith [hEnd'.1,hEnd'.2]) hh
      have hSep':EssentialMarkedPair num r (P:=P) (h:=h) (Sum.inr D):=by
        dsimp [EssentialMarkedPair,D]
        push_cast at hSep ⊢
        rcases hSep with hs|hs
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine Or.inr ⟨Sum.inr D,⟨hi,hSep'⟩,n,β,hStart,?_,hβ⟩
      change (β.path 1).re∈Ioo (paddedLo num r i v'+(n+(m-k-n):ℤ)) (paddedHi num r i v'+(n+(m-k-n):ℤ))
      rwa [show n+(m-k-n)=m-k by omega]
  · subst e
    let a:Arc P h:=⟨i,j,T,T',L,hNt⟩
    let D:SideDatum P h b:=⟨a,u',v',n,m⟩
    exact Or.inr ⟨Sum.inl (Quotient.mk _ D),⟨⟨D,rfl,hi,hj⟩,trivial⟩,D,rfl,β,hStart,hβ,y,hFinish,hLim⟩

theorem actual_AL_completed_inner_intrinsic_gap {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {m₀:ℕ}{Y K K' M M':Set ℂ}(H₀:ℂ≃ₜℂ)
    (hK:IsCompact K)(hK':IsCompact K')(hKF:K⊆filledJuliaSet d c)(hKF':K'⊆filledJuliaSet d c)
    (hMK:M⊆K)(hMK':M'⊆K')
    {φ θ φ' θ':ℂ→ℂ}{P:Option (Fin m₀)→ℂ→ℂ}{h:Option (Fin m₀)→ℝ}{N:Option (Fin m₀)→Filter ℂ}
    (H:Sys Y N P h)(hY:IsOpen Y){i j:Option (Fin m₀)}(hi:i≠none)(hj:j≠none)
    (E:ExteriorPair (H₀ '' K) φ θ)(E':ExteriorPair (H₀ '' K') φ' θ')
    (hYK:Y⊆(H₀ '' K)ᶜ)(hYK':Y⊆(H₀ '' K')ᶜ)
    (R:ReflectedOrdinaryEnd θ (P i) (h i))(R':ReflectedOrdinaryEnd θ' (P j) (h j))
    {b:ℕ}(num:Option (Fin m₀)→ℕ)(r:Option (Fin m₀)→ℕ→ℝ)(hBound:∀i,num i≤b)
    (hr:∀(i:Option (Fin m₀))(v:ℕ),v<num i → r i v<r i (v+1))(hTurn:∀i,r i (num i)=r i 0+1)
    (hm:0<num i)(hn:0<num j)
    (hlt:∀k<num i,r i k<r i (k+1))(hlt':∀k<num j,r j k<r j (k+1))
    (hper:r i (num i)=r i 0+1)(hper':r j (num j)=r j 0+1)
    (hMarks:∀x:ℝ,x∈actualSewnRealRayMarks hd c M H₀ R↔∃v:Fin (num i),∃k:ℤ,x=r i v+k)
    (hMarks':∀x:ℝ,x∈actualSewnRealRayMarks hd c M' H₀ R'↔∃v:Fin (num j),∃k:ℤ,x=r j v+k)
    {p q:ℂ}(γ:Path p q)
    (hp:p∈H₀ '' K)(hpM:p∉H₀ '' M)(hq:q∈H₀ '' K')(hqM:q∉H₀ '' M')
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y):
    InnerTrivialOrHopRep (P:=P) (h:=h) (b:=b) (paddedLo num r) (paddedHi num r) γ.toContinuousMap∨
      ∃c:IntrinsicClass P h b,InnerEssentialClass num r c∧actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c γ.toContinuousMap:=by
  obtain ⟨x,y,u,v,a,b',hx,hy,T,T',L,e,β,hβ0,hβ,hClass⟩:=actual_completed_sewn_gap_full_class hd hc H₀
    hK hK' hKF hKF' hMK hMK' H hY E E' hYK hYK' R R' (r i) (r j) hm hn hlt hlt' hper hper' hMarks hMarks'
    γ hp hpM hq hqM hγ
  exact actual_AL_inner_marked_gap_assignment num r hBound hr hTurn hi hj u v a b' hx hy L γ.toContinuousMap β hβ0 hβ hClass


end GeneralMultibrot.ActualALMeasuredSelection
