#pragma once
// CTLD's interfaces take a rewindable FILE* and a file name. Restrict both
// to the caller's private LAB_SCRATCH directory when set. On Linux, mkstemp
// creates 0600 files. Never construct a predictable shared /tmp file name.
#include <unistd.h>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <cstdio>
namespace lab {
struct Scratch {
    static std::string name(){
        const char* d=std::getenv("LAB_SCRATCH");
        std::string path=std::string(d&&*d?d:"/tmp")+"/ctld-XXXXXX";
        int fd=mkstemp(path.data());
        if(fd<0)throw std::runtime_error("cannot create scratch file");
        close(fd);
        return path;
    }
    std::string path;
    FILE* fp=nullptr;
    Scratch():path(name()){
        try{
            auto n=name();
            fp=std::fopen(n.c_str(),"w+b");std::remove(n.c_str());
            if(!fp)throw std::runtime_error("cannot open object scratch file");
        }catch(...){std::remove(path.c_str());throw;}
    }
    Scratch(const Scratch&)=delete;
    Scratch& operator=(const Scratch&)=delete;
    ~Scratch(){if(fp)std::fclose(fp);std::remove(path.c_str());}
};
}
