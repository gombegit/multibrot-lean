/- Physical adapter from one common whole-window ordered atlas to the
literal trimmed raw ordinal blocks. Fixed first/last offsets are
proved, not supplied. This supplies the geometric hLocal ingredient
of ActualALRawOrdinalClassBorel on a fixed rational stratum. -/
module
public import GeneralMultibrot.ActualALFullContactsOrdinalAgreement
public import GeneralMultibrot.ActualALMeasuredCutOffsetConstancy
public import GeneralMultibrot.ActualALWholeOrdinalGapBlock
@[expose] public section
noncomputable section
open Set Complex Function
open scoped unitInterval
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALWindowCutChoice GeneralMultibrot.ActualALCompactContactRegistry
open GeneralMultibrot.ActualALFullContactsOrdinalAgreement
open GeneralMultibrot.ActualALMeasuredCutOffsetConstancy
open GeneralMultibrot.ActualALWholeOrdinalGapBlock
namespace GeneralMultibrot.ActualALTrimmedRawLocalBlock
set_option maxHeartbeats 1500000
local notation "J₀"=> ((Ioo (0:ℝ) 1) : Type _)

theorem actual_trimmed_raw_local_block
    {B:Set ℝ}{n m:ℕ}(A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))
    (D:FullContacts A Prim (Λ:=B))(C:ContactData A (Λ:=B))
    (a b:B→ℕ)(hFirst:∀x,firstPred A Prim D (b x) x)
    (hLast:∀x,lastPred A Prim D b (a x) x)
    (hN:C.N=(fun x=>b x-a x))(ht:C.t=(fun i x=>D.t (a x+i) x))(hg:C.g=D.g)
    (q:ℂ→ℂ){u₀ u₁ l r:ℝ}
    (hq:ContinuousOn q (Icc u₀ u₁ ×ℂ Icc l r))
    (hAmbient:MapsTo q (Icc u₀ u₁ ×ℂ Icc l r) A.W)
    (hWin:∀x:B,D.l x=l∧D.r x=r)
    (hEval:∀(x:B) (t:ℝ),D.g x t=q ((x.val:ℂ)+(t:ℂ)*Complex.I))
    (V:Set ℝ)(H:Fin m→ℝ→ℝ)(hH:∀j,ContinuousOn (H j) V)
    (x₀:B)(hOrd:∀x∈V,StrictMono (fun j=>H j x))
    (hExact:∀x∈V,∀y:ℝ,((x:ℂ)+(y:ℂ)*Complex.I∈Icc u₀ u₁ ×ℂ Icc l r∧
      ∃i,q ((x:ℂ)+(y:ℂ)*Complex.I)∈A.isle i\A.intr i)↔∃j:Fin m,H j x=y)
    {δ:ℝ}(hδ:0<δ)(hBlock:Icc (x₀.val-δ) (x₀.val+δ)⊆V)
    (hCoord:Icc (x₀.val-δ) (x₀.val+δ)⊆Icc u₀ u₁):
    let X:Set ℂ:=(A.Wᶜ∪⋃i,A.isle i)ᶜ
    (∀y:B,|y.val-x₀.val|<δ→C.N y=C.N x₀)∧
      ∀k:ℕ,k<C.N x₀→
      ((∀y:B,|y.val-x₀.val|<δ→C.g y ((C.t k y+C.t (k+1) y)/2)∉X)∨
        ((∀y:B,|y.val-x₀.val|<δ→C.g y ((C.t k y+C.t (k+1) y)/2)∈X)∧
          ∀y:B,|y.val-x₀.val|<δ→
            ∃G:unitInterval×J₀→↥X,IsProperMap G∧
              (∀u:J₀,(G (0,u):ℂ)=C.g x₀ (C.t k x₀+(u:ℝ)*(C.t (k+1) x₀-C.t k x₀)))∧
              ∀u:J₀,(G (1,u):ℂ)=C.g y (C.t k y+(u:ℝ)*(C.t (k+1) y-C.t k y)))):=by
  classical
  let I₀:=Icc (x₀.val-δ) (x₀.val+δ)
  let X:Set ℂ:=(A.Wᶜ∪⋃i,A.isle i)ᶜ
  have hx₀:x₀.val∈I₀:=⟨by linarith,by linarith⟩
  have hMem(y:B)(hy:|y.val-x₀.val|<δ):y.val∈I₀:=by
    have hh:=abs_lt.1 hy
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  obtain ⟨⟨e,hE⟩,hGaps⟩:=actual_whole_ordinal_gap_block A q hq hAmbient V H hH
    x₀.val hOrd hExact hx₀.1 hx₀.2 hBlock
  have hRank(y:B)(hy:y.val∈I₀):
      D.N y=m∧∀j:Fin m,D.t j.val y=H j y.val:=by
    apply actual_full_contacts_ordinal_agreement A Prim D (fun j=>H j y.val) y (hOrd _ (hBlock hy))
    intro t
    rw [(hWin y).1,(hWin y).2,hEval]
    have hY:y.val∈Icc u₀ u₁:=hCoord hy
    change (t∈Icc l r∧q ((y.val:ℂ)+(t:ℂ)*Complex.I)∈boundarySet A)↔_
    simpa only [Complex.mem_reProdIm,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add,
      hY,true_and,boundarySet,mem_iUnion,mem_diff] using hExact y.val (hBlock hy) t
  have hWord(y:B)(hy:y.val∈I₀)(j:Fin m):D.g y (D.t j.val y)∈A.isle (e j):=by
    rw [(hRank y hy).2 j,hEval]
    exact hE j y.val hy
  have hOffsets(y:B)(hy:y.val∈I₀):a x₀=a y∧b x₀=b y:=
    actual_measured_cut_offset_constancy A Prim D a b hFirst hLast e x₀ y
      (hRank x₀ hx₀).1 (hRank y hy).1 (hWord x₀ hx₀) (hWord y hy)
  refine ⟨fun y hy=>by simp only [hN,←(hOffsets y (hMem y hy)).1,←(hOffsets y (hMem y hy)).2],?_⟩
  intro k hk
  have hkm:a x₀+k+1<m:=by
    have hBM:b x₀<m:=(hRank x₀ hx₀).1 ▸ (hFirst x₀).1
    have hAB:a x₀<b x₀:=(hLast x₀).1
    simp only [hN] at hk
    omega
  let j:Fin m:=⟨a x₀+k,by omega⟩
  let j':Fin m:=⟨a x₀+k+1,hkm⟩
  have hT(y:B)(hy:y.val∈I₀):C.t k y=H j y.val∧C.t (k+1) y=H j' y.val:=by
    simp only [ht,←(hOffsets y hy).1]
    exact ⟨(hRank y hy).2 j,by
      rw [show a x₀+(k+1)=a x₀+k+1 by omega]
      exact (hRank y hy).2 j'⟩
  have hG(y:B)(hy:y.val∈I₀)(u:ℝ):C.g y u=q ((y.val:ℂ)+(u:ℂ)*Complex.I):=by rw [hg,hEval]
  have hMid(y:B)(hy:y.val∈I₀):((C.t k y+C.t (k+1) y)/2)∈Ioo (H j y.val) (H j' y.val):=by
    rw [(hT y hy).1,(hT y hy).2]
    have hh:H j y.val<H j' y.val:=hOrd _ (hBlock hy) (show j<j' from by change a x₀+k<a x₀+k+1;omega)
    constructor <;> linarith
  rcases hGaps (a x₀+k) hkm with ⟨hFree,hHom⟩|⟨i,hIn⟩
  · refine Or.inr ⟨fun y hy=>?_,?_⟩
    · rw [hG y (hMem y hy)]
      exact hFree _ (hMem y hy) _ (hMid y (hMem y hy))
    · intro y hy
      have hyI:=hMem y hy
      by_cases hxy:x₀.val≤y.val
      · obtain ⟨G,hGPr,h0,h1⟩:=hHom x₀.val y.val hx₀ hyI hxy
        exact ⟨G,hGPr,fun u=>by rw [hG x₀ hx₀,(hT x₀ hx₀).1,(hT x₀ hx₀).2];simpa using h0 u,
          fun u=>by rw [hG y hyI,(hT y hyI).1,(hT y hyI).2];simpa using h1 u⟩
      · obtain ⟨G,hGPr,h0,h1⟩:=hHom y.val x₀.val hyI hx₀ (le_of_not_ge hxy)
        let R:unitInterval×J₀≃ₜunitInterval×J₀:=unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl J₀)
        refine ⟨G∘R,hGPr.comp R.isProperMap,?_,?_⟩
        · intro u
          rw [hG x₀ hx₀,(hT x₀ hx₀).1,(hT x₀ hx₀).2]
          change (G (unitInterval.symm 0,u):ℂ)=_
          simpa using h1 u
        · intro u
          rw [hG y hyI,(hT y hyI).1,(hT y hyI).2]
          change (G (unitInterval.symm 1,u):ℂ)=_
          simpa using h0 u
  · refine Or.inl fun y hy=>?_
    rw [hG y (hMem y hy)]
    intro hX
    have hC:=hIn y.val (hMem y hy) _ (hMid y (hMem y hy))
    exact hX (Or.inr (mem_iUnion.2 ⟨i,A.sub i hC⟩))
end GeneralMultibrot.ActualALTrimmedRawLocalBlock
