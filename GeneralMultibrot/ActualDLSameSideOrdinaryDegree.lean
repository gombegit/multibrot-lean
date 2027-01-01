/-
Degree-independent exact two-sheet selection on the ordinary ideal circle.
Only strict order, the actual covering degree and integer marks are used.
The analytic angular boundary map is NOT assumed to be a power map.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedIntervalTransport
public import GeneralMultibrot.CanonicalOrdinaryCircleIntervals
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualDLSameSideOrdinaryDegree
set_option maxHeartbeats 1000000

/-- Two independently chosen reflected strip charts at the same
actual physical ordinary circle have a common normalized real
angle coordinate. The two anchors share exactly the same ordinary phase. -/
theorem actual_common_ordinary_axis {θ P Q:ℂ→ℂ}{h k:ℝ}
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ Q k)
    {b:ℝ→ℝ}{e:ℤ}(he:0<e)(hbc:Continuous b)(hbm:StrictMono b)
    (hbp:∀x,b (x+1)=b x+e)(x₀:ℝ)
    (hFix:R.axisPhase x₀=R'.axisPhase (b x₀)):
    ∃s t g:ℝ→ℝ,
      Continuous s∧StrictMono s∧Surjective s∧s x₀=0∧(∀x,s (x+1)=s x+1)∧
      Continuous t∧StrictMono t∧Surjective t∧t (b x₀)=0∧(∀x,t (x+1)=t x+1)∧
      (∀ x,R.axisPhase x=R.axisPhase x₀*exp ((-(2*Real.pi*s x):ℝ)*I))∧
      (∀ x,R'.axisPhase x=R.axisPhase x₀*exp ((-(2*Real.pi*t x):ℝ)*I))∧
      Continuous g∧StrictMono g∧Surjective g∧g 0=0∧(∀x,g (x+1)=g x+e)∧
      (∀x,g (s x)=t (b x)):=by
  let a:=2*Real.pi
  have ha:0<a:=Real.two_pi_pos
  let s:ℝ→ℝ:=fun x=>(R.b x₀-R.b x)/a
  let t:ℝ→ℝ:=fun x=>(R'.b (b x₀)-R'.b x)/a
  have hsc:Continuous s:=(continuous_const.sub R.bc).div_const _
  have htc:Continuous t:=(continuous_const.sub R'.bc).div_const _
  have hsm:StrictMono s:=fun x y hxy=>(div_lt_div_iff_of_pos_right ha).2 (sub_lt_sub_left (R.ba hxy) _)
  have htm:StrictMono t:=fun x y hxy=>(div_lt_div_iff_of_pos_right ha).2 (sub_lt_sub_left (R'.ba hxy) _)
  have hs0:s x₀=0:=by simp[s]
  have ht0:t (b x₀)=0:=by simp[t]
  have hsp:∀x,s (x+1)=s x+1:=by
    intro x;dsimp[s];rw[R.bp];field_simp[ha.ne'];ring
  have htp:∀x,t (x+1)=t x+1:=by
    intro x;dsimp[t];rw[R'.bp];field_simp[ha.ne'];ring
  have hss:Surjective s:=actual_periodic_real_cover_surjective (e:=1) (by omega) hsc (by simpa using hsp)
  have hts:Surjective t:=actual_periodic_real_cover_surjective (e:=1) (by omega) htc (by simpa using htp)
  have hPhaseS(x:ℝ):R.axisPhase x=R.axisPhase x₀*exp ((-(2*Real.pi*s x):ℝ)*I):=by
    rw[ReflectedOrdinaryEnd.axisPhase,ReflectedOrdinaryEnd.axisPhase,←exp_add]
    congr 1
    have hh:R.b x=R.b x₀-(2*Real.pi*s x):=by dsimp[s,a];field_simp[Real.pi_ne_zero];ring
    push_cast
    rw[hh]
    push_cast
    ring
  have hPhaseT(x:ℝ):R'.axisPhase x=R.axisPhase x₀*exp ((-(2*Real.pi*t x):ℝ)*I):=by
    rw[hFix,ReflectedOrdinaryEnd.axisPhase,ReflectedOrdinaryEnd.axisPhase,←exp_add]
    congr 1
    have hh:R'.b x=R'.b (b x₀)-(2*Real.pi*t x):=by dsimp[t,a];field_simp[Real.pi_ne_zero];ring
    push_cast
    rw[hh]
    push_cast
    ring
  let r:=invFun s
  have hsr:RightInverse r s:=rightInverse_invFun hss
  have hrs:LeftInverse r s:=leftInverse_invFun hsm.injective
  have hrm:StrictMono r:=by
    intro x y hxy
    exact hsm.lt_iff_lt.1 (by rw[hsr x,hsr y];exact hxy)
  have hrc:Continuous r:=hrm.monotone.continuous_of_surjective hrs.surjective
  have hrp:∀x,r (x+1)=r x+1:=by
    intro x;apply hsm.injective;rw[hsr,hsp,hsr]
  have htpZ:∀x (n:ℤ),t (x+n)=t x+n:=by
    intro x n
    induction n using Int.induction_on with
    | zero=>simp
    | succ n ih=>push_cast at ih ⊢;rw[show x+((n:ℝ)+1)=x+(n:ℝ)+1 by ring,htp,ih];ring
    | pred n ih=>
      have heq:=htp (x+(-n-1:ℤ))
      push_cast at heq ih ⊢
      rw[show x+(-(n:ℝ)-1)+1=x+(-(n:ℝ)) by ring,ih] at heq
      linarith
  let g:ℝ→ℝ:=t∘b∘r
  have hgc:Continuous g:=htc.comp (hbc.comp hrc)
  have hgm:StrictMono g:=htm.comp (hbm.comp hrm)
  have hgs:Surjective g:=hts.comp ((actual_periodic_real_cover_surjective he hbc hbp).comp hrs.surjective)
  have hg0:g 0=0:=by
    calc
      g 0=g (s x₀):=congrArg g hs0.symm
      _=0:=by change t (b (r (s x₀)))=0;rw[hrs,ht0]
  have hgp:∀x,g (x+1)=g x+e:=by
    intro x;change t (b (r (x+1)))=t (b (r x))+e;rw[hrp,hbp,htpZ]
  exact ⟨s,t,g,hsc,hsm,hss,hs0,hsp,htc,htm,hts,ht0,htp,hPhaseS,hPhaseT,
    hgc,hgm,hgs,hg0,hgp,fun x=>by change t (b (r (s x)))=t (b x);rw[hrs]⟩

/-- On a marked physical same-petal circle choose two consecutive
preimages of one fixed mark. Through TWO actual degree-d turns, the
same whole side admits two distinct deck translates within itself.
No Euclidean lower bound for its ordinary angular length is needed. -/
theorem actual_two_same_side_degree_intervals {d:ℕ}(hd:2≤d)
    {g h:ℝ→ℝ}(hg:StrictMono g)(hgs:Surjective g)(hh:StrictMono h)(hhs:Surjective h)
    (hh0:h 0=0)(hhp:∀x,h (x+1)=h x+(d:ℝ))
    {u v:ℝ}(hu:0≤u)(hv:v≤1)(huv:u<v){i:ℤ}
    (hgu:g u=i)(hgv:g v=i+1):
    ∃ u₁ v₁ u₂ v₂:ℝ, ∃ j k:ℤ,
      u≤u₁∧u₁<v₁∧v₁≤u₂∧u₂<v₂∧v₂≤v∧
      h (g u₁)=u+j∧h (g v₁)=v+j∧
      h (g u₂)=u+k∧h (g v₂)=v+k∧
      j=d*i∧k=j+1∧¬(j:ℤ)≡k [ZMOD (d:ℤ)^2]∧
      (h∘g) '' Ioo u₁ v₁=Ioo (u+j) (v+j)∧
      (h∘g) '' Ioo u₂ v₂=Ioo (u+k) (v+k):=by
  have hhZ:∀n:ℤ,h n=(d:ℝ)*n:=by
    intro n
    induction n using Int.induction_on with
    | zero=>simpa using hh0
    | succ n ih=>push_cast at ih ⊢;rw[hhp,ih];ring
    | pred n ih=>
      have hp:=hhp (-n-1:ℤ)
      push_cast at hp ih ⊢
      rw[show (-(n:ℝ)-1)+1= -(n:ℝ) by ring,ih] at hp
      linarith
  let j:ℤ:=d*i
  let k:ℤ:=j+1
  let F:=h∘g
  have hFm:StrictMono F:=hh.comp hg
  have hFs:Surjective F:=hhs.comp hgs
  have hFu:F u=j:=by change h (g u)=j;rw[hgu,hhZ];dsimp[j];push_cast <;> rfl
  have hFv:F v=k+(d-1:ℕ):=by
    change h (g v)=(k:ℝ)+↑(d-1)
    rw[hgv,←Int.cast_one,←Int.cast_add,hhZ]
    dsimp[k,j];push_cast [Nat.cast_sub (by omega:1≤d)]
    ring
  obtain ⟨u₁,hu₁⟩:=hFs (u+j)
  obtain ⟨v₁,hv₁⟩:=hFs (v+j)
  obtain ⟨u₂,hu₂⟩:=hFs (u+k)
  obtain ⟨v₂,hv₂⟩:=hFs (v+k)
  have hdR:(1:ℝ)≤↑(d-1):=by exact_mod_cast (show 1≤d-1 by omega)
  have hOrd:u≤u₁∧u₁<v₁∧v₁≤u₂∧u₂<v₂∧v₂≤v:=by
    refine ⟨hFm.le_iff_le.1 (by rw[hFu,hu₁];linarith),
      hFm.lt_iff_lt.1 (by rw[hu₁,hv₁];linarith),
      hFm.le_iff_le.1 (by rw[hv₁,hu₂];dsimp[k];push_cast;linarith),
      hFm.lt_iff_lt.1 (by rw[hu₂,hv₂];linarith),
      hFm.le_iff_le.1 (by rw[hv₂,hFv];linarith)⟩
  have hN:¬(j:ℤ)≡k [ZMOD (d:ℤ)^2]:=by
    intro he
    have he':(d:ℤ)^2∣k-j:=Int.modEq_iff_dvd.1 he
    have hOne:k-j=1:=by dsimp[k];ring
    rw[hOne] at he'
    have hpos:1<(d:ℤ)^2:=by
      have hdZ:2≤(d:ℤ):=by exact_mod_cast hd
      nlinarith
    exact (not_le_of_gt hpos) (Int.le_of_dvd (by norm_num) he')
  have hImage(a b:ℝ):F '' Ioo a b=Ioo (F a) (F b):=by
    ext w;constructor
    · rintro ⟨x,hx,rfl⟩;exact ⟨hFm hx.1,hFm hx.2⟩
    · intro hw;obtain ⟨x,rfl⟩:=hFs w
      exact ⟨x,⟨hFm.lt_iff_lt.1 hw.1,hFm.lt_iff_lt.1 hw.2⟩,rfl⟩
  exact ⟨u₁,v₁,u₂,v₂,j,k,hOrd.1,hOrd.2.1,hOrd.2.2.1,hOrd.2.2.2.1,hOrd.2.2.2.2,
    hu₁,hv₁,hu₂,hv₂,rfl,rfl,hN,by rw[hImage,hu₁,hv₁],by rw[hImage,hu₂,hv₂]⟩

end GeneralMultibrot.ActualDLSameSideOrdinaryDegree
