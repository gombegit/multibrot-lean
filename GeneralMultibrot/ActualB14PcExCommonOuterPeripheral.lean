/- The common moving-base arc of PcEx is retained once for
every selected access. Exact path algebra then produces ONE
outer peripheral loop and a separate actual inner loop at
each terminal puncture. -/
module
public import GeneralMultibrot.ActualB14PcExLandedSuffixPeripheral
public import GeneralMultibrot.ActualB13ReferenceArmTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 3500000

private theorem rev_rev (f:ℝ→ℂ):reversePath (reversePath f)=f:=by
  funext t;dsimp[reversePath];congr 1;ring

private theorem full_path_mono {O V:Set ℂ}{a b:ℂ}{f:ℝ→ℂ}
    (F:FullPath O a b f)(h:O⊆V):FullPath V a b f:=⟨F.1,F.2.1.mono_right h,F.2.2⟩

/-- Two common exterior arms yield a single common outer
loop; all differences left at a proper terminal are confined
to that terminal's genuine punctured disk. -/
theorem actual_PcEx_common_outer_and_inner_peripherals
    {ι:Type*}{O W:Set ℂ}{o p:ℂ}{u v:ℝ→ℂ}
    (U:FullPath W o p u)(V:FullPath W o p v)(hW:W⊆O)
    (m a:ι→ℂ)(f g r:ι→ℝ→ℂ)(A B:ι→Set ℂ)
    (hF:∀i,FullPath O p (m i) (f i))(hG:∀i,FullPath O p (m i) (g i))
    (hRad:∀i,LandedPath (B i) (m i) (a i) (r i))
    (hB:∀i,B i⊆O)(hA:∀i,IsOpen (A i))(hM:∀i,a i∈A i)
    (hAB:∀i,A i∩O⊆B i)
    (hClass:∀i,Lnd O (GeneralMultibrot.ActualB13LandedPathClass.join u (GeneralMultibrot.ActualB13LandedPathClass.join (f i) (r i))) (GeneralMultibrot.ActualB13LandedPathClass.join v (GeneralMultibrot.ActualB13LandedPathClass.join (g i) (r i)))):
    let outer:=GeneralMultibrot.ActualB13LandedPathClass.join (reversePath u) v
    FullPath W p p outer∧
    ∃inner:ι→ℝ→ℂ,(∀i,FullPath (B i) (m i) (m i) (inner i))∧
      ∀i,Lnd O (f i) (GeneralMultibrot.ActualB13LandedPathClass.join outer (GeneralMultibrot.ActualB13LandedPathClass.join (g i) (inner i))):=by
  classical
  intro outer
  have U':FullPath O o p u:=full_path_mono U hW
  have V':FullPath O o p v:=full_path_mono V hW
  have hOuter:FullPath W p p outer:=U.reverse.cat V
  have hOuter':FullPath O p p outer:=full_path_mono hOuter hW
  refine ⟨hOuter,?_⟩
  have hEach(i:ι):∃l:ℝ→ℂ,FullPath (B i) (m i) (m i) l∧
      Lnd O (f i) (GeneralMultibrot.ActualB13LandedPathClass.join outer (GeneralMultibrot.ActualB13LandedPathClass.join (g i) l)):=by
    let R:=hRad i
    have R':LandedPath O (m i) (a i) (r i):=⟨R.1,R.2.1.mono_right (hB i),R.2.2⟩
    have hFR:LandedPath O p (a i) (GeneralMultibrot.ActualB13LandedPathClass.join (f i) (r i)):=
      ⟨join_continuous (hF i).1 R'.1 ((hF i).2.2.2.trans R'.2.2.1.symm),
        fun t ht=>by
          by_cases he:t≤1/2
          · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos he];exact (hF i).2.1 ⟨by linarith[ht.1],by linarith⟩
          · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg he];exact R'.2.1 ⟨by linarith,by linarith[ht.2]⟩,
        (join_zero _ _).trans (hF i).2.2.1,(join_one _ _).trans R'.2.2.2⟩
    have hPre:=U'.reverse.refl_class.cat (hClass i) (by
      rw[join_zero];exact U'.reverse.2.2.2.trans U'.2.2.1.symm)
    have hCancel:=actual_reference_arm_cancel U'.reverse hFR
    rw[rev_rev] at hCancel
    have hRight:=actual_landed_concat_assoc U'.reverse V'
      (show LandedPath O p (a i) (GeneralMultibrot.ActualB13LandedPathClass.join (g i) (r i)) from
        ⟨join_continuous (hG i).1 R'.1 ((hG i).2.2.2.trans R'.2.2.1.symm),
         fun t ht=>by
           by_cases he:t≤1/2
           · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos he];exact (hG i).2.1 ⟨by linarith[ht.1],by linarith⟩
           · rw[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg he];exact R'.2.1 ⟨by linarith,by linarith[ht.2]⟩,
         (join_zero _ _).trans (hG i).2.2.1,(join_one _ _).trans R'.2.2.2⟩)
    have hAssoc:=actual_landed_concat_assoc hOuter' (hG i) R'
    have hSuffix:Lnd O (GeneralMultibrot.ActualB13LandedPathClass.join (f i) (r i)) (GeneralMultibrot.ActualB13LandedPathClass.join (GeneralMultibrot.ActualB13LandedPathClass.join outer (g i)) (r i)):=
      hCancel.symm.trans (hPre.trans (hRight.symm.trans hAssoc.symm))
    obtain ⟨l,hl,he⟩:=actual_PcEx_landed_suffix_peripheral (hF i) (hOuter'.cat (hG i))
      (hRad i) (hB i) (hA i) (hM i) (hAB i) hSuffix
    exact ⟨l,hl,he.trans (actual_landed_concat_assoc hOuter' (hG i) (full_path_mono hl (hB i)).asLanded)⟩
  choose inner hInner hClasses using hEach
  exact ⟨inner,hInner,hClasses⟩

/-- A moving-start marked isotopy gives the full landed class
with its actual starting-point trace retained. No condition
is imposed on the endpoint's deleted status. -/
theorem actual_PcEx_moving_marked_landed_map
    {O V:Set ℂ}{F G:ℂ→ℂ}{P : (ℝ × ℂ) → ℂ}
    (hP:ContinuousOn P (I₁×ˢ(univ:Set ℂ)))
    (hStart:∀z,P (0,z)=F z)(hFinish:∀z,P (1,z)=G z)
    (hMap:∀s∈I₁,MapsTo (fun z=>P (s,z)) O V)
    {o a a':ℂ}{r:ℝ→ℂ}(R:LandedPath O o a r)
    (hEnd:∀s∈I₁,P (s,a)=a'):
    Lnd V (F∘r) (GeneralMultibrot.ActualB13LandedPathClass.join (fun s=>P (s,o)) (G∘r)):=by
  let H : (ℝ × ℝ) → ℂ:=fun p=>P (p.1,r (1-p.2))
  have hc:ContinuousOn H (I₁×ˢI₁):=
    hP.comp (continuous_fst.continuousOn.prodMk
      (R.1.comp (continuous_const.sub continuous_snd).continuousOn
        (fun p hp=>⟨by linarith[hp.2.2],by linarith[hp.2.1]⟩)))
      (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hm:MapsTo H (I₁×ˢIoc 0 1) V:=fun p hp=>hMap p.1 hp.1
    (R.2.1 (show 1-p.2∈I₀ from ⟨by linarith[hp.2.2],by linarith[hp.2.1]⟩))
  have hen:∀s∈I₁,H (s,0)=a':=by intro s hs;dsimp[H];rw[sub_zero,R.2.2.2,hEnd s hs]
  have he:=actual_moving_base_landed_arc_class one_pos hc hm hen
  dsimp at he
  apply he.congr
  · intro t ht
    simp only[H,one_mul,Function.comp_apply,hStart]
    congr 1
    ring
  · intro t ht
    by_cases h:t≤1/2
    · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_pos h,H,sub_self,R.2.2.1]
    · simp only[GeneralMultibrot.ActualB13LandedPathClass.join,if_neg h,H,one_mul,Function.comp_apply,hFinish]
      congr 1
      ring

end GeneralMultibrot.ActualB14PieceQc
