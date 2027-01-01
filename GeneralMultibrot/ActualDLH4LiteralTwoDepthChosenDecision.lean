/- The actual literal two-depth decision uses one original
marked rectangle and its exact canonical width-one interval.
Every full measured earlier prefix at either depth carries the
native real lower label obtained from its own literal middle.
The native return integer does not vary with the leaf; the
two depth integers need not agree. -/
module
public import GeneralMultibrot.ActualDLH4ChooseExactRawNativeLabels
public import GeneralMultibrot.ActualDLH4CommonReferenceTwoDepthBand
public import GeneralMultibrot.ActualDLH4LaggedSelectedContactNative
public import GeneralMultibrot.ActualDLH4NativeCanonicalRealComparison
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLLaggedPhysicalRecord
noncomputable section
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry

theorem actual_H4_literal_two_depth_native_labels_and_decision
    {ι₀ ι₁ κ J₀ J₁:Type*}
    {Y₀ Y₁ YT:Set ℂ}{N₀:ι₀→Filter ℂ}{N₁:ι₁→Filter ℂ}{N:κ→Filter ℂ}
    {P₀:ι₀→ℂ→ℂ}{P₁:ι₁→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h₀:ι₀→ℝ}{h₁:ι₁→ℝ}{k:κ→ℝ}
    {HT:Sys YT N Q k}
    {a₀:Arc P₀ h₀}{a₁:Arc P₁ h₁}{b:Arc Q k}{F₀ F₁:ℂ→ℂ}
    (C₀:MarkedCoverIso (P₀ a₀.e) (Q b.e) F₀ (h₀ a₀.e) (k b.e))
    (C₁:MarkedCoverIso (P₁ a₁.e) (Q b.e) F₁ (h₁ a₁.e) (k b.e))
    (M:MarkedFlower HT b)(hW:5<M.R.W)
    (x₀:J₀→ℝ)(x₁:J₁→ℝ)
    (hx₀:∀i,x₀ i∈Ioo 0 (M.R.W-2))(hx₁:∀i,x₁ i∈Ioo 0 (M.R.W-2))
    {v₀:J₀→ℝ→ℂ}{v₁:J₁→ℝ→ℂ}{s₀:J₀→ℝ}{s₁:J₁→ℝ}
    (Mid₀:∀i:J₀,LiteralLaggedMiddle (N:=N₀) (a:=a₀) (YS:=Y₀) (v:=v₀ i) C₀ M (s₀ i))
    (Mid₁:∀i:J₁,LiteralLaggedMiddle (N:=N₁) (a:=a₁) (YS:=Y₁) (v:=v₁ i) C₁ M (s₁ i))
    {E₀ S₀ N₀' T₀ ν₀ E₁ S₁ N₁' T₁ ν₁:ℝ→ℝ}
    (hE₀:StrictMono E₀)(hE₀s:Surjective E₀)(hE₀p:∀x,E₀ (x+1)=E₀ x+1)
    (hS₀:StrictMono S₀)(hS₀s:Surjective S₀)(hS₀p:∀x,S₀ (x+1)=S₀ x+1)
    (hE₁:StrictMono E₁)(hE₁p:∀x,E₁ (x+1)=E₁ x+1)
    (hS₁:StrictMono S₁)(hS₁s:Surjective S₁)(hS₁p:∀x,S₁ (x+1)=S₁ x+1)
    (hT₀s:Surjective T₀)(hT₁s:Surjective T₁)
    {j₀ j₁:ℤ}
    (hRet₀:∀v η:ℝ,N₀' v=T₀ η→E₀ (C₀.b v)=S₀ (ν₀ η)+j₀)
    (hRet₁:∀v η:ℝ,N₁' v=T₁ η→E₁ (C₁.b v)=S₁ (ν₁ η)+j₁)
    {u₀ y₀ η₀ y₁ η₁ w₀ w₁:ℝ}
    (hRefOld₀:S₀ y₀=E₀ u₀)(hRefOld₁:S₁ y₁=E₁ u₀)
    (hPin₀:C₀.b w₀=u₀)(hPin₁:C₁.b w₁=u₀)
    (hRefNew₀:N₀' w₀=T₀ η₀)(hRefNew₁:N₁' w₁=T₁ η₁)
    :∃u:J₀→ℝ,∃U:J₁→ℝ,∃X:J₀→ℝ,∃X':J₁→ℝ,∃H:J₀→ℝ,∃H':J₁→ℝ,
      (∀i,M.lower (u i)=x₀ i+1∧S₀ (X i)=E₀ (u i)∧N₀' ((Mid₀ i).β.path 0).re=T₀ (H i))∧
      (∀i,M.lower (U i)=x₁ i+1∧S₁ (X' i)=E₁ (U i)∧N₁' ((Mid₁ i).β.path 0).re=T₁ (H' i))∧
      ((∀i:J₁,|X' i-y₁|≤(18:ℝ)∧|ν₁ (H' i)-ν₁ η₁|≤(18:ℝ))∨
      (∀i:J₀,17<X i-y₀∧ν₀ (H i)-ν₀ η₀≤X i-y₀+1)∨
      (∀i:J₀,X i-y₀< -17∧X i-y₀-1≤ν₀ (H i)-ν₀ η₀)):=by
  obtain ⟨u,X,H,hShort⟩:=actual_H4_choose_exact_raw_native_labels (N:=N₀) (Eg:=E₀) (Ep:=N₀') C₀ M x₀ hx₀ Mid₀ hS₀s hT₀s
  obtain ⟨U,X',H',hLong⟩:=actual_H4_choose_exact_raw_native_labels (N:=N₁) (Eg:=E₁) (Ep:=N₁') C₁ M x₁ hx₁ Mid₁ hS₁s hT₁s
  exact ⟨u,U,X,X',H,H',
    fun i=>⟨(hShort i).1,(hShort i).2.1,(hShort i).2.2.symm⟩,
    fun i=>⟨(hLong i).1,(hLong i).2.1,(hLong i).2.2.symm⟩,
    actual_H4_literal_two_depth_native_decision (N₀:=N₀) (N₁:=N₁) C₀ C₁ M hW x₀ x₁ hx₀ hx₁ Mid₀ Mid₁
      hE₀ hE₀s hE₀p hS₀ hS₀s hS₀p hE₁ hE₁p hS₁ hS₁p hRet₀ hRet₁
      hRefOld₀ hRefOld₁ hPin₀ hPin₁ hRefNew₀ hRefNew₁ u U X X' H H'
      (fun i=>⟨(hShort i).1,(hShort i).2.1,(hShort i).2.2.symm⟩)
      (fun i=>⟨(hLong i).1,(hLong i).2.1,(hLong i).2.2.symm⟩)⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
