/- Actual AL3.0/6.3. The full intrinsic oriented class of one
literal completed physical path is unique for the complete actual
padded-and-sorted ordinary side partition. This matches earlier
and compressed representatives without relying on width.
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
public import GeneralMultibrot.CanonicalActualPaddedSideMarks

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualSortedDeckIndex
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicClassUniqueness
set_option maxHeartbeats 2600000

/-- Two intervals with the same actual selected real mark are
exactly the same active sorted side and have the same integer turn.
Zero-length padding is excluded by actual membership. -/
theorem actual_padded_overlap_unique {ι:Type*}{b:ℕ}
    (num:ι→ℕ)(r:ι→ℕ→ℝ)(hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))
    (hper:∀e,r e (num e)=r e 0+1){e:ι}{i j:Fin b}{n m:ℤ}{x:ℝ}
    (hi:x∈Ioo (paddedLo num r e i+n) (paddedHi num r e i+n))
    (hj:x∈Ioo (paddedLo num r e j+m) (paddedHi num r e j+m)):
    i=j∧n=m:=by
  have hi':i.val<num e:=(actual_active_padded_side num r hr).mp (by linarith [hi.1,hi.2])
  have hj':j.val<num e:=(actual_active_padded_side num r hr).mp (by linarith [hj.1,hj.2])
  let U:=actualIncreasingSidePartition num r hr hper
  let i':Fin (num e):=⟨i.val,hi'⟩
  let j':Fin (num e):=⟨j.val,hj'⟩
  have hI:x∈Ioo (U.lo e i'+n) (U.hi e i'+n):=by
    simpa [U,actualIncreasingSidePartition,i',paddedLo,paddedHi,hi'] using hi
  have hJ:x∈Ioo (U.lo e j'+m) (U.hi e j'+m):=by
    simpa [U,actualIncreasingSidePartition,j',paddedLo,paddedHi,hj'] using hj
  have he: r e i'+n=r e j'+m:=(U.overlap e i' j' n m ⟨x,hI,hJ⟩).1
  obtain ⟨hij,hn⟩:=actual_sorted_mark_and_turn_unique (r e) (hr e) (hper e) he
  have hv:i.val=j.val:=congrArg (fun k:Fin (num e)=>k.val) hij
  exact ⟨Fin.ext hv,hn⟩

/-- Two full actual nontrivial marked path representatives with
the same physical projected path have identical oriented class.
-/
theorem actual_nontrivial_intrinsic_rep_unique {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hper:∀e,r e (num e)=r e 0+1)
    (D E:SideDatum P h b)(α:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ)
    (β:ProperIdealPath (h E.arc.e) 0 (h E.arc.e) univ univ)
    (hα:(α.path 0).re∈Ioo (paddedLo num r D.arc.e D.left+D.lx) (paddedHi num r D.arc.e D.left+D.lx))
    (hβ:(β.path 0).re∈Ioo (paddedLo num r E.arc.e E.left+E.lx) (paddedHi num r E.arc.e E.left+E.lx))
    (hp:∀t∈Ioo (0:I) 1,P D.arc.e (α.path t)=P E.arc.e (β.path t))
    {x y:ℝ}
    (hx:x∈Ioo (paddedLo num r D.arc.f D.right+D.rx) (paddedHi num r D.arc.f D.right+D.rx))
    (hy:y∈Ioo (paddedLo num r E.arc.f E.right+E.rx) (paddedHi num r E.arc.f E.right+E.rx))
    (hαLim:Tendsto (D.arc.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h D.arc.f)] (x:ℂ)))
    (hβLim:Tendsto (E.arc.T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h E.arc.f)] (y:ℂ))):
    D.Equiv E:=by
  obtain ⟨he,hf,n,m,hNear,hFar,hSquare⟩:=actual_equal_nontrivial_path_decks H D.arc E.arc α β hp hαLim hβLim
  have hA:(β.path 0).re∈Ioo (paddedLo num r D.arc.e D.left+(D.lx+n:ℤ)) (paddedHi num r D.arc.e D.left+(D.lx+n:ℤ)):=by
    push_cast
    exact ⟨by linarith [hα.1],by linarith [hα.2]⟩
  have hB:(β.path 0).re∈Ioo (paddedLo num r D.arc.e E.left+E.lx) (paddedHi num r D.arc.e E.left+E.lx):=by rwa [he]
  obtain ⟨hl,hn⟩:=actual_padded_overlap_unique num r hr hper hA hB
  have hC:y∈Ioo (paddedLo num r D.arc.f D.right+(D.rx+m:ℤ)) (paddedHi num r D.arc.f D.right+(D.rx+m:ℤ)):=by
    push_cast
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hD:y∈Ioo (paddedLo num r D.arc.f E.right+E.rx) (paddedHi num r D.arc.f E.right+E.rx):=by rwa [hf]
  obtain ⟨hr',hm⟩:=actual_padded_overlap_unique num r hr hper hC hD
  exact ⟨he,hf,hl,hr',n,m,hn,hm,hSquare⟩

/-- Full actual intrinsic class uniqueness, including both
nontrivial and peripheral cases. A proper upper-boundary lift
cannot be the same physical path as a lower-lower lift.
-/
theorem actual_intrinsic_rep_unique_sorted {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hper:∀e,r e (num e)=r e 0+1)
    {c c':IntrinsicClass P h b}(γ:C(I,ℂ))
    (hC:actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c γ)
    (hC':actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) c' γ):c=c':=by
  cases c with
  | inl q=>
    obtain ⟨D,hD,α,hα,hP,x,hx,hLim⟩:=hC
    cases c' with
    | inl q'=>
      obtain ⟨E,hE,β,hβ,hQ,y,hy,hLim'⟩:=hC'
      have he:=actual_nontrivial_intrinsic_rep_unique H num r hr hper D E α β hα hβ
        (fun t ht=>(hP t ht).trans (hQ t ht).symm) hx hy
        (hLim.comp (actual_AL_terminal_strip_limit α)) (hLim'.comp (actual_AL_terminal_strip_limit β))
      rw [←hD,←hE]
      exact congrArg Sum.inl (Quotient.sound he)
    | inr E=>
      obtain ⟨m,β,hβ,hβ',hQ⟩:=hC'
      obtain ⟨he,n,hn⟩:=actual_equal_proper_initial_deck H α β (fun t ht=>(hP t ht).trans (hQ t ht).symm)
      have he':(β.path 1).im=(α.path 1).im:=by simpa using congrArg Complex.im (hn 1)
      rw [β.finish.2,α.finish.2] at he'
      exact False.elim ((H.pos _).ne' he'.symm)
  | inr D=>
    obtain ⟨s,α,hα,hα',hP⟩:=hC
    cases c' with
    | inl q'=>
      obtain ⟨E,hE,β,hβ,hQ,y,hy,hLim⟩:=hC'
      obtain ⟨he,n,hn⟩:=actual_equal_proper_initial_deck H α β (fun t ht=>(hP t ht).trans (hQ t ht).symm)
      have he':(β.path 1).im=(α.path 1).im:=by simpa using congrArg Complex.im (hn 1)
      rw [β.finish.2,α.finish.2] at he'
      exact False.elim ((H.pos _).ne' he')
    | inr E=>
      obtain ⟨t,β,hβ,hβ',hQ⟩:=hC'
      obtain ⟨he,n,hn⟩:=actual_equal_proper_initial_deck H α β (fun t ht=>(hP t ht).trans (hQ t ht).symm)
      have h0:(β.path 0).re=(α.path 0).re+n:=by simpa using congrArg Complex.re (hn 0)
      have h1:(β.path 1).re=(α.path 1).re+n:=by simpa using congrArg Complex.re (hn 1)
      have hA:(β.path 0).re∈Ioo (paddedLo num r D.endId D.left+(s+n:ℤ)) (paddedHi num r D.endId D.left+(s+n:ℤ)):=by
        push_cast
        exact ⟨by linarith[hα.1],by linarith[hα.2]⟩
      have hB:(β.path 0).re∈Ioo (paddedLo num r D.endId E.left+t) (paddedHi num r D.endId E.left+t):=by rwa [he]
      obtain ⟨hl,ht⟩:=actual_padded_overlap_unique num r hr hper hA hB
      have hA':(β.path 1).re∈Ioo (paddedLo num r D.endId D.right+(s+D.turn+n:ℤ)) (paddedHi num r D.endId D.right+(s+D.turn+n:ℤ)):=by
        push_cast at hα' ⊢
        exact ⟨by linarith[hα'.1],by linarith[hα'.2]⟩
      have hB':(β.path 1).re∈Ioo (paddedLo num r D.endId E.right+(t+E.turn:ℤ)) (paddedHi num r D.endId E.right+(t+E.turn:ℤ)):=by rwa [he]
      obtain ⟨hr',ht'⟩:=actual_padded_overlap_unique num r hr hper hA' hB'
      have hturn:D.turn=E.turn:=by omega
      congr 1
      rcases D with ⟨e,a,b,n'⟩;rcases E with ⟨e',c,d,m'⟩
      congr

end GeneralMultibrot.CanonicalActualIntrinsicClassUniqueness
