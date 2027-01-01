/-
Private general-degree Multibrot AL S4. Compose actual marked
peripheral strip lifts of consecutive physical return steps; their
deck degrees multiply, their actual lower-end filters compose, and
the composite is independent of the chosen marked lift up to an
integer translation. No global physical iterate degree substituted.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.ActualPeripheralReturnChain
set_option maxHeartbeats 1300000

def chainLift (T:ℕ→ℂ→ℂ):ℕ→ℂ→ℂ
  | 0=>id
  | n+1=>chainLift T n∘T n

def chainDegree (e:ℕ→ℤ):ℕ→ℤ
  | 0=>1
  | n+1=>chainDegree e n*e n

/-- Actual composition preserves the real physical commuting relation,
exact positive local deck multiplicity, analytic regularity, and the
actual lower-end filter through every finite chain. -/
theorem actual_peripheral_chain_lift {F:ℂ→ℂ}{P T:ℕ→ℂ→ℂ}{h:ℕ→ℝ}{e:ℕ→ℤ}
    (hd:∀n,DifferentiableOn ℂ (T n) (S (h (n+1))))
    (hm:∀n,MapsTo (T n) (S (h (n+1))) (S (h n)))
    (he:∀n,0<e n)
    (hRel:∀n z,z∈S (h (n+1))→P n (T n z)=F (P (n+1) z))
    (hPer:∀n z,z∈S (h (n+1))→T n (z+1)=T n z+(e n:ℂ))
    (hLow:∀n η,0<η→∃δ>0,∀z∈S (h (n+1)),z.im<δ→(T n z).im<η):
    ∀n,DifferentiableOn ℂ (chainLift T n) (S (h n))∧
      MapsTo (chainLift T n) (S (h n)) (S (h 0))∧0<chainDegree e n∧
      (∀z∈S (h n),P 0 (chainLift T n z)=(F^[n]) (P n z))∧
      (∀z∈S (h n),chainLift T n (z+1)=chainLift T n z+(chainDegree e n:ℂ))∧
      ∀η>0,∃δ>0,∀z∈S (h n),z.im<δ→(chainLift T n z).im<η:=by
  intro n
  induction n with
  | zero=>
    refine ⟨differentiableOn_id,mapsTo_id _,by simp [chainDegree],?_,?_,?_⟩
    · simp [chainLift]
    · simp [chainLift,chainDegree]
    · exact fun η hη=>⟨η,hη,fun z _ hz=>hz⟩
  | succ n ih=>
    obtain ⟨hnd,hnm,hne,hnR,hnP,hnL⟩:=ih
    refine ⟨hnd.comp (hd n) (hm n),hnm.comp (hm n),mul_pos hne (he n),?_,?_,?_⟩
    · intro z hz
      change P 0 (chainLift T n (T n z))=(F^[n+1]) (P (n+1) z)
      rw [hnR _ (hm n hz),hRel n z hz,iterate_succ_apply]
    · intro z hz
      change chainLift T n (T n (z+1))=chainLift T n (T n z)+(chainDegree e (n+1):ℂ)
      rw [hPer n z hz,actual_peripheral_lift_int_shift hnP _ (hm n hz),chainDegree]
      push_cast;ring
    · intro η hη
      obtain ⟨ε,hε,hεL⟩:=hnL η hη
      obtain ⟨δ,hδ,hδL⟩:=hLow n ε hε
      exact ⟨δ,hδ,fun z hz hzδ=>hεL _ (hm n hz) (hδL _ hz hzδ)⟩

/-- Any two true low-marked lifts of the same physical composition
have exactly the same local deck index. They differ by an actual
integer translation, found in the injective low collar. -/
theorem actual_peripheral_degree_unique {Y:Set ℂ}{N:Filter ℂ}{Q T U G:ℂ→ℂ}{h k:ℝ}{e f:ℤ}
    (hh:0<h)(B:AF Y N Q k)
    (hTc:ContinuousOn T (S h))(hUc:ContinuousOn U (S h))
    (hTm:MapsTo T (S h) (S k))(hUm:MapsTo U (S h) (S k))
    (hT:∀z∈S h,Q (T z)=G z)(hU:∀z∈S h,Q (U z)=G z)
    (hTp:∀z∈S h,T (z+1)=T z+(e:ℂ))(hUp:∀z∈S h,U (z+1)=U z+(f:ℂ))
    (hTL:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)
    (hUL:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(U z).im<η):e=f:=by
  obtain ⟨ε,hε,hInj⟩:=B.inj
  obtain ⟨a,ha,hTa⟩:=hTL ε hε
  obtain ⟨b,hb,hUb⟩:=hUL ε hε
  let r:=min h (min a b)/2
  have hr:0<r:=half_pos (lt_min hh (lt_min ha hb))
  have hrh:r<h:=(half_lt_self (lt_min hh (lt_min ha hb))).trans_le (min_le_left _ _)
  let z:ℂ:=(r:ℝ)*I
  have hz:z∈S h:=by simp [z,S,hr,hrh]
  have hra:r<a:=(half_lt_self (lt_min hh (lt_min ha hb))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrb:r<b:=(half_lt_self (lt_min hh (lt_min ha hb))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨l,hl⟩:=hInj (T z) (hTm hz) (U z) (hUm hz)
    (hTa z hz (by simpa [z] using hra)) (hUb z hz (by simpa [z] using hrb)) ((hT z hz).trans (hU z hz).symm)
  have hEq:∀w∈S h,U w=T w+l:=B.uniq (convex_S h).isPreconnected hUc (hTc.add continuousOn_const) hUm
    (fun w hw=>by rw [B.per (hTm hw) l,hU w hw,hT w hw]) hz hl
  have hz':z+1∈S h:=by simpa using CanonicalIdeal.add_mem hz 1
  have h1:=hEq (z+1) hz'
  rw [hUp z hz,hTp z hz,hEq z hz] at h1
  have h2:=congrArg Complex.re h1
  simp at h2
  exact_mod_cast (show (e:ℝ)=(f:ℝ) by linarith)

end GeneralMultibrot.ActualPeripheralReturnChain
