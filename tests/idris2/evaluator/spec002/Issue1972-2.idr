namespace Hidden
  export
  COUNT : Nat
  COUNT = 42

%spec count
test : (count : Nat) -> String
test Z = "Done"
test (S k) = test k

main : IO ()
main = putStrLn $ test COUNT
