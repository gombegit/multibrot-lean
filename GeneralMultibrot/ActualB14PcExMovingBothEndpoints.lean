/- Exact relative path class through a moving marked square.
Moving starts and ends both contribute their literal tracks.
These identities permit cancelling the two signed peripheral
words without reducing general paths to winding vectors. -/
module
public import GeneralMultibrot.ActualB14PcExLandedSuffixPeripheral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3300000

private theorem rv_rv (f:ℝ→ℂ):reversePath (reversePath f)=f:=by
  funext t;dsimp[reversePath];congr 1;ring

/-- Both actual boundary routes of a continuous square in O
have exactly the same full fixed-end class. -/
theorem actual_PcEx_square_boundary_class {O:Set ℂ}{H:ℝ×ℝ→ℂ}
    (hC:ContinuousOn H (I₁×ˢI₁))(hM:MapsTo H (I₁×ˢI₁) O):
    Lnd O (GeneralMultibrot.ActualB13LandedPathClass.join (fun t=>H (0,t)) (fun t=>H (t,1)))
      (GeneralMultibrot.ActualB13LandedPathClass.join (fun t=>H (t,0)) (fun t=>H (1,t))):=by
  let l:ℝ→ℝ:=fun t=>max 0 (2*t-1)
  let u:ℝ→ℝ:=fun t=>min 1 (2*t)
  have hl:Continuous l:=by dsimp[l];fun_prop
  have hu:Continuous u:=by dsimp[u];fun_prop
  have hlM:MapsTo l I₁ I₁:=fun t ht=>⟨le_max_left _ _,max_le zero_le_one (by linarith[ht.2])⟩
  have huM:MapsTo u I₁ I₁:=fun t ht=>⟨le_min zero_le_one (by linarith[ht.1]),min_le_left _ _⟩
  let E:ℝ×ℝ→ℝ×ℝ:=fun z=>((1-z.1)*l z.2+z.1*u z.2,(1-z.1)*u z.2+z.1*l z.2)
  have hEc:Continuous E:=by dsimp[E];fun_prop
  have hEm:MapsTo E (I₁×ˢI₁) (I₁×ˢI₁):=by
    intro z hz
    have hL:=hlM hz.2
    have hU:=huM hz.2
    have h1:0≤1-z.1:=sub_nonneg.2 hz.1.2
    have h2:0≤z.1:=hz.1.1
    refine ⟨⟨add_nonneg (mul_nonneg h1 hL.1) (mul_nonneg h2 hU.1),?_⟩,
      ⟨add_nonneg (mul_nonneg h1 hU.1) (mul_nonneg h2 hL.1),?_⟩⟩
    · have hL':(1-z.1)*l z.2≤1-z.1:=by simpa using mul_le_mul_of_nonneg_left hL.2 h1
      have hU':z.1*u z.2≤z.1:=by simpa using mul_le_mul_of_nonneg_left hU.2 h2
      dsimp[E];linarith
    · have hL':z.1*l z.2≤z.1:=by simpa using mul_le_mul_of_nonneg_left hL.2 h2
      have hU':(1-z.1)*u z.2≤1-z.1:=by simpa using mul_le_mul_of_nonneg_left hU.2 h1
      dsimp[E];linarith
  let G:=H∘E
  refine ⟨G,hC.comp hEc.continuousOn hEm,(hM.comp hEm).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht
    by_cases he:t≤1/2
    · have hl0:l t=0:=by dsimp[l];exact max_eq_left (by linarith)
      have hu0:u t=2*t:=by dsimp[u];exact min_eq_right (by linarith)
      have he':t≤(2:ℝ)⁻¹:=by simpa only [one_div] using he
      simp[G,E,hl0,hu0,GeneralMultibrot.ActualB13LandedPathClass.join,he']
    · have hl1:l t=2*t-1:=by dsimp[l];exact max_eq_right (by linarith)
      have hu1:u t=1:=by dsimp[u];exact min_eq_left (by linarith)
      have he':¬t≤(2:ℝ)⁻¹:=by simpa only [one_div] using he
      simp[G,E,hl1,hu1,GeneralMultibrot.ActualB13LandedPathClass.join,he']
  · intro s hs
    constructor
    · simp[G,E,l,u,GeneralMultibrot.ActualB13LandedPathClass.join]
    · have hl1:l 1=1:=by norm_num[l]
      have hu1:u 1=1:=by norm_num[u]
      have he:E (s,1)=(1,1):=by dsimp[E];rw[hl1,hu1];congr 1 <;> ring
      rw [join_one]
      simp [G,he]

/-- A full square with moving endpoints evaluates the final
path class as reverse(start trace) · initial path · end trace. -/
theorem actual_PcEx_moving_full_arc_class {O:Set ℂ}{H:ℝ×ℝ→ℂ}
    (hC:ContinuousOn H (I₁×ˢI₁))(hM:MapsTo H (I₁×ˢI₁) O):
    Lnd O (fun t=>H (1,t))
      (GeneralMultibrot.ActualB13LandedPathClass.join (reversePath (fun t=>H (t,0))) (GeneralMultibrot.ActualB13LandedPathClass.join (fun t=>H (0,t)) (fun t=>H (t,1)))):=by
  let a:=fun t:ℝ=>H (t,0)
  let b:=fun t:ℝ=>H (t,1)
  let f:=fun t:ℝ=>H (0,t)
  let g:=fun t:ℝ=>H (1,t)
  have A:FullPath O (H (0,0)) (H (1,0)) a:=
    ⟨hC.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,zI⟩),
      fun t ht=>hM ⟨ht,zI⟩,rfl,rfl⟩
  have G:FullPath O (H (1,0)) (H (1,1)) g:=
    ⟨hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨oI,ht⟩),
      fun t ht=>hM ⟨oI,ht⟩,rfl,rfl⟩
  have hS:=actual_PcEx_square_boundary_class hC hM
  change Lnd O (GeneralMultibrot.ActualB13LandedPathClass.join f b) (GeneralMultibrot.ActualB13LandedPathClass.join a g) at hS
  have hP:=A.reverse.refl_class.cat hS.symm (by simp[reversePath,join_zero])
  have hCancel:=actual_reference_arm_cancel A.reverse G.asLanded
  rw[rv_rv] at hCancel
  exact hCancel.symm.trans hP

/-- Cancel the exact two peripheral factors of the marked arc.
No winding-number test in the whole punctured plane is used. -/
theorem actual_PcEx_cancel_peripheral_pair {O:Set ℂ}{p q:ℂ}{a b f g T:ℝ→ℂ}
    (A:FullPath O p p a)(B:FullPath O q q b)(F:FullPath O p q f)(G:FullPath O p q g)
    (hBefore:Lnd O f (GeneralMultibrot.ActualB13LandedPathClass.join a (GeneralMultibrot.ActualB13LandedPathClass.join g (reversePath b))))
    (hAfter:Lnd O T (GeneralMultibrot.ActualB13LandedPathClass.join (reversePath a) (GeneralMultibrot.ActualB13LandedPathClass.join f b))):
    Lnd O T g:=by
  have hFB:=hBefore.cat B.refl_class (F.2.2.2.trans B.2.2.1.symm)
  have hAssoc:=actual_landed_concat_assoc A (G.cat B.reverse) B.asLanded
  have hRight:=actual_PcEx_full_right_backtrack G B.reverse
  rw[rv_rv] at hRight
  have hAB:=hAssoc.trans (A.refl_class.cat hRight (by rw[join_zero,join_zero];exact A.2.2.2.trans G.2.2.1.symm))
  have hL:=A.reverse.refl_class.cat (hFB.trans hAB) (by rw[join_zero];exact A.reverse.2.2.2.trans F.2.2.1.symm)
  have hCancel:=actual_reference_arm_cancel A.reverse G.asLanded
  rw[rv_rv] at hCancel
  exact hAfter.trans (hL.trans hCancel)

end GeneralMultibrot.ActualB14PieceQc
