/- True topological marked two-end lift square for the normalized
hybrid model. Destination transitions are genuine analytic AF
cover lifts. Nontriviality is reflected by actual source-fiber
injectivity and exact +1 peripheral turn, not an arbitrary
symbolic marked arc map. -/
module
public import GeneralMultibrot.ActualALTopologicalEndTransport
public import GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALTopologicalEndTransport
noncomputable section
namespace GeneralMultibrot.ActualALTopologicalArcMap
set_option maxHeartbeats 1600000

theorem topological_end_int_period {P Q J:ℂ→ℂ}{h k:ℝ}
    (E:TopologicalEndTransport P Q J h k){z:ℂ}(hz:z∈S h)(n:ℤ):E.T (z+n)=E.T z+n:=by
  have hNat(w:ℂ)(hw:w∈S h)(m:ℕ):E.T (w+m)=E.T w+m:=by
    induction m with
    | zero=>simp
    | succ m ih=>
      have hwm:w+(m:ℂ)∈S h:=by simpa using CanonicalIdeal.add_mem hw (m:ℤ)
      rw[show w+((m+1:ℕ):ℂ)=w+m+1 by push_cast;ring,E.period _ hwm,ih]
      push_cast;ring
  cases n with
  | ofNat n=>exact_mod_cast hNat z hz n
  | negSucc n=>
    have hzn:=CanonicalIdeal.add_mem hz (Int.negSucc n)
    have he:=hNat (z+(Int.negSucc n:ℂ)) hzn (n+1)
    rw[show z+(Int.negSucc n:ℂ)+((n+1:ℕ):ℂ)=z by push_cast;ring] at he
    push_cast at he ⊢
    linear_combination -he

theorem actual_topological_two_end_square {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (a:Arc P h)(U:TopologicalEndTransport (P a.e) (Q a.e) J (h a.e) (k a.e))
    (V:TopologicalEndTransport (P a.f) (Q a.f) J (h a.f) (k a.f)):
    ∃ T R,Lift (Q a.e) (Q a.f) (k a.e) (k a.f) T R∧
      (∀z∈S (h a.e),T (U.T z)=V.T (a.T z))∧∀z∈S (h a.f),R (V.T z)=U.T (a.T' z):=by
  let z₀:ℂ:=(h a.e/2:ℝ)*I
  have hz:z₀∈S (h a.e):=by change 0<z₀.im∧z₀.im<h a.e;simp[z₀,H.pos]
  let w₀:=a.T z₀
  have hw:w₀∈S (h a.f):=a.L.m hz
  have hbase:Q a.e (U.T z₀)=Q a.f (V.T w₀):=by rw[U.phys _ hz,V.phys _ hw];exact congrArg J (a.L.c _ hz).symm
  obtain ⟨T,R,L,h0⟩:=(K.af a.e).exists_lift (K.af a.f) (U.maps hz) (V.maps hw) hbase
  have hSq:∀z∈S (h a.e),T (U.T z)=V.T (a.T z):=(K.af a.f).uniq
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected
    (L.d.continuousOn.comp U.cont U.maps) (V.cont.comp a.L.d.continuousOn a.L.m)
    (L.m.comp U.maps) (fun z hz=>by rw[L.c _ (U.maps hz),U.phys _ hz,V.phys _ (a.L.m hz),a.L.c _ hz]) hz h0
  refine ⟨T,R,L,hSq,?_⟩
  intro z hz'
  have hE:=hSq _ (a.L.m' hz')
  rw[a.L.r _ hz'] at hE
  have hh:=congrArg R hE
  rw[L.l _ (U.maps (a.L.m' hz'))] at hh
  exact hh.symm

theorem actual_topological_arc_image {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀i z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    (a:Arc P h):
    ∃b:Arc Q k,b.e=a.e∧b.f=a.f∧
      ∀z∈S (h a.e),b.T ((E a.e).T z)=(E a.f).T (a.T z):=by
  obtain ⟨T,R,L,hSq,_⟩:=actual_topological_two_end_square H K a (E a.e) (E a.f)
  have hNt:Nt (k a.e) (k a.f) T:=by
    rcases K.dich L with hN|⟨he,n,hn⟩
    · exact hN
    · exfalso
      rcases a with ⟨i,j,A,A',L₀,N₀⟩
      change i=j at he;subst j
      let z:ℂ:=(h i/4:ℝ)*I
      have hz:z∈S (h i/2):=by
        have hh:=H.pos i
        change 0<z.im∧z.im<h i/2
        simp[z];constructor <;> linarith
      have hz':z∈S (h i):=half_sub (H.pos i) hz
      have he:(E i).T (A z)=(E i).T (z+n):=by
        rw[←hSq z hz',hn _ ((E i).maps hz'),topological_end_int_period (E i) hz' n]
      have hp:P i (A z)=P i (z+n):=(L₀.c z hz').trans ((H.af i).per hz' n).symm
      exact N₀ z hz (by rw[hfib i _ (L₀.m hz') _ (CanonicalIdeal.add_mem hz' n) hp he];exact CanonicalIdeal.add_mem hz n)
  exact ⟨⟨a.e,a.f,T,R,L,hNt⟩,rfl,rfl,hSq⟩

end GeneralMultibrot.ActualALTopologicalArcMap
